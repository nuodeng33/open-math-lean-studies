"""Exact ranks of single-frequency fits and a normal Hessian in MAIS O6.

The group order is five. Fourier coordinates complexify the real Jacobian
and make every entry rational over Q(i). No trigonometric approximation
enters this check.
"""

import sympy as sp


ORDER = 5
PRIME = 101
IMAGINARY_MOD_PRIME = 10


def add(left, right):
    return [x+y for x, y in zip(left, right, strict=True)]


def scale(vector, coefficient):
    return [coefficient*x for x in vector]


def frequency(k):
    cosine = [sp.S.Zero]*ORDER
    sine = [sp.S.Zero]*ORDER
    cosine[k] = cosine[-k] = sp.Rational(1,2)
    sine[k], sine[-k] = -sp.I/2, sp.I/2
    return cosine, sine


def unit_grid(left, right, dc=0):
    z = [0]*ORDER**2
    z[0] = dc
    for k in range(ORDER):
        z[ORDER*k] += left[k]
        z[k] += right[k]
    return z


def grid_product(left, right, modulus=None):
    values = []
    for a in range(ORDER):
        for b in range(ORDER):
            value = sum(
                left[ORDER*i+j]*right[ORDER*((a-i)%ORDER)+(b-j)%ORDER]
                for i in range(ORDER) for j in range(ORDER)
            )
            values.append(value if modulus is None else value % modulus)
    return values


def output_grid(feature, column):
    return [sp.expand(coefficient*x) for coefficient in column for x in feature]


def fourier_units(rotated):
    """Preactivations in Fourier coordinates, with one DC sum per unit."""
    unit_specs = []
    dc_column = [sp.Rational(1,ORDER)]+[sp.S.Zero]*(ORDER-1)
    for k, rotate in enumerate(rotated, 1):
        c, s = frequency(k)
        vc, vs = scale(c,sp.Rational(1,ORDER)), scale(s,sp.Rational(1,ORDER))
        unit_specs.extend([(c,c,0,vc),(s,scale(s,-1),0,vc)])
        if rotate:
            plus, minus = add(c,s), add(c,scale(s,-1))
            unit_specs.extend([
                (plus,plus,0,scale(vs,sp.Rational(1,2))),
                (minus,scale(minus,-1),0,scale(vs,sp.Rational(1,2))),
            ])
        else:
            unit_specs.extend([(s,c,0,vs),(c,s,0,vs)])
        dc_column = add(dc_column,scale(add(vc,vs),-2))
    zeros = [sp.S.Zero]*ORDER
    unit_specs.append((zeros,zeros,1,dc_column))
    return [(unit_grid(a,b,d),v) for a,b,d,v in unit_specs]


def rank_101_units():
    """Two pairs per orbit, with a different basis of output directions."""
    units = []
    per_unit_normalization = []
    dc_column = [sp.Rational(1,ORDER)]+[sp.S.Zero]*(ORDER-1)
    directions = ([(1,0),(2,1)],[(-1,2),(2,-1)])
    for k,pairs in enumerate(directions,1):
        c,s = frequency(k)
        doubled = sp.Matrix([[x*x-y*y,2*x*y] for x,y in pairs]).T
        coefficients = doubled.inv()
        for j,(x,y) in enumerate(pairs):
            u = add(scale(c,x),scale(s,y))
            perpendicular = add(scale(c,-y),scale(s,x))
            v = scale(add(scale(c,coefficients[j,0]),scale(s,coefficients[j,1])),sp.Rational(1,ORDER))
            units.extend([
                (unit_grid(u,u),v),
                (unit_grid(perpendicular,scale(perpendicular,-1)),v),
            ])
            normalization = x*x+y*y
            per_unit_normalization.extend([normalization]*2)
            dc_column = add(dc_column,scale(v,-2*normalization))
    zeros = [sp.S.Zero]*ORDER
    units.append((unit_grid(zeros,zeros,1),dc_column))
    per_unit_normalization.append(1)

    # Normalize each harmonic lookup table to unit coefficient norm and
    # rescale its output column in compensation. The DC tables are 1/2.
    output_sq = ORDER*sum(
        factor**2*sp.expand(value*sp.conjugate(value))
        for (_,v),factor in zip(units,per_unit_normalization,strict=True)
        for value in v
    )
    assert output_sq == sp.Rational(3433,1440)
    input_sq = 8*ORDER+sp.Rational(ORDER,2)
    assert input_sq+output_sq == sp.Rational(64633,1440) < sp.Rational(451,10)
    return units


def exact_jacobian(units):
    zeros = [sp.S.Zero]*ORDER
    directions = [[sp.Integer(i==j) for i in range(ORDER)] for j in range(ORDER)]
    cols = []
    value = [sp.S.Zero]*ORDER**3
    for u, v in units:
        square = grid_product(u,u)
        value = add(value,output_grid(square,v))
        cols.extend(output_grid(square,e) for e in directions)
        for e in directions:
            cols.append(output_grid(scale(grid_product(u,unit_grid(e,zeros)),2),v))
            cols.append(output_grid(scale(grid_product(u,unit_grid(zeros,e)),2),v))
    target = [
        sp.Rational(1,ORDER) if i==j==(-k)%ORDER else sp.S.Zero
        for k in range(ORDER) for i in range(ORDER) for j in range(ORDER)
    ]
    assert value == target
    return list(zip(*cols))


def reduce_scalar(value):
    def rational_mod(x):
        return int(x.p)*pow(int(x.q),-1,PRIME)

    return (
        rational_mod(sp.re(value))+IMAGINARY_MOD_PRIME*rational_mod(sp.im(value))
    ) % PRIME


def nullspace_mod(matrix):
    rows = [list(row) for row in matrix]
    width = len(rows[0])
    pivots = []
    for j in range(width):
        index = len(pivots)
        k = next((k for k in range(index,len(rows)) if rows[k][j]),None)
        if k is None:
            continue
        rows[index], rows[k] = rows[k], rows[index]
        inverse = pow(rows[index][j],-1,PRIME)
        rows[index] = [(x*inverse)%PRIME for x in rows[index]]
        for k, row in enumerate(rows):
            if k != index and row[j]:
                rows[k] = [(x-row[j]*y)%PRIME for x,y in zip(row,rows[index],strict=True)]
        pivots.append(j)

    basis = []
    for j in range(width):
        if j not in pivots:
            vector = [0]*width
            vector[j] = 1
            for i,k in enumerate(pivots):
                vector[k] = -rows[i][j]%PRIME
            basis.append(vector)
    return basis


def unpack_derivative(direction):
    for j in range(0,len(direction),15):
        block = direction[j:j+15]
        yield unit_grid(block[5:15:2],block[6:15:2]), block[:5]


def hessian_direction(units, first, second, modulus=None):
    result = [0]*ORDER**3
    for (u,v),(a,w),(b,x) in zip(
        units,unpack_derivative(first),unpack_derivative(second),strict=True,
    ):
        ab = grid_product(a,b,modulus)
        ua = grid_product(u,a,modulus)
        ub = grid_product(u,b,modulus)
        for k in range(ORDER):
            for j in range(ORDER**2):
                result[ORDER**2*k+j] += 2*(v[k]*ab[j]+x[k]*ua[j]+w[k]*ub[j])
    if modulus is None:
        return list(map(sp.expand,result))
    return [coefficient%modulus for coefficient in result]


def lift_null_vectors(matrix, indices):
    domain = matrix.to_DM().convert_to(sp.QQ_I).to_dense()
    mod = [[reduce_scalar(value) for value in row] for row in matrix.tolist()]
    reduced_null = nullspace_mod(mod)
    # In this basis each free index is the last nonzero entry of its vector.
    free = [max(j for j,value in enumerate(v) if value) for v in reduced_null]
    basis = domain.nullspace().transpose().to_dense()
    all_indices = list(range(basis.shape[1]))
    assert len(free)==len(all_indices)
    at_free = basis.extract(free,all_indices)
    lifted = basis*at_free.inv().extract(all_indices,indices)
    assert (domain*lifted).is_zero_matrix
    vectors = lifted.transpose().to_Matrix().tolist()
    assert [list(map(reduce_scalar,v)) for v in vectors]==[reduced_null[i] for i in indices]
    return vectors


def verify_rank_101():
    units = rank_101_units()
    jacobian = sp.Matrix(exact_jacobian(units))
    rank = jacobian.to_DM().convert_to(sp.QQ_I).rank()
    assert rank == 101
    right = lift_null_vectors(jacobian,[3,32,16,33])
    left = lift_null_vectors(jacobian.T,[7,5])
    assert jacobian.cols==135 and jacobian.rows==125
    expected = {
        (0,1):(-sp.Rational(16,5)+sp.Rational(8,5)*sp.I,0),
        (2,3):(0,sp.Rational(16,15)+sp.Rational(8,15)*sp.I),
    }
    for i,a in enumerate(right):
        for j,b in enumerate(right[i:],i):
            h = hessian_direction(units,a,b)
            entries = tuple(sp.expand(sum(x*y for x,y in zip(v,h,strict=True))) for v in left)
            assert entries == expected.get((i,j),(0,0))
    print(f"changed output directions: exact Jacobian rank {rank}")
    print("two disjoint quadratic products on a four-dimensional complex kernel slice")


def verify():
    assert (IMAGINARY_MOD_PRIME**2+1)%PRIME == 0
    for rotations, expected in (
        ((False,False),105), ((True,False),104),
        ((False,True),103), ((True,True),102),
    ):
        units = fourier_units(rotations)
        jacobian = exact_jacobian(units)
        exact_rank = sp.Matrix(jacobian).to_DM().convert_to(sp.QQ_I).rank()
        assert exact_rank == expected
        print(f"rotated sine pairs {rotations}: exact Jacobian rank {exact_rank}")

    reduced = [list(map(reduce_scalar,row)) for row in jacobian]
    right = nullspace_mod(reduced)
    left = nullspace_mod(list(zip(*reduced)))
    assert len(right) == 135-102 and len(left) == 125-102
    units_mod = [(list(map(reduce_scalar,u)),list(map(reduce_scalar,v))) for u,v in units]
    x,y,dual = right[3],right[31],left[7]

    def hessian_entry(a,b):
        direction = hessian_direction(units_mod,a,b,PRIME)
        return sum(x*y for x,y in zip(dual,direction,strict=True))%PRIME

    a,b,d = hessian_entry(x,x),hessian_entry(x,y),hessian_entry(y,y)
    assert (a,b,d)==(0,75,0)
    assert (a*d-b*b)%PRIME==31
    print("rank-2 normal Hessian: principal determinant 31 modulo 101")
    verify_rank_101()



if __name__ == "__main__":
    verify()
