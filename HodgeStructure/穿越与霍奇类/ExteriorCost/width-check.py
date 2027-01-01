"""Finite exact checks for width-all, not a proof of the general statements.

Use F_101[w]/w^n and 2 by 2 matrices with N acting by t on t^2=w^h.
Storage is a sparse dict with keys (w-degree, t-degree).  Compute the
ordinary rank by lifting all input basis vectors and Gaussian elimination.
"""
from itertools import product
from math import comb

prime = 101

def evaluate(a, m, b, first, nil):
    n, c, L = a*b*m, 2*a-2, (a-2)*b+1
    q = a*b*(first-1)
    R = (a*(m-first+1)-2)//c
    delta = a*m-c*R
    width = (b+R-1)//R
    ell = (delta-2)*b+2-q
    assert 0 < ell <= n
    def add(x, y, r=1):
        z = x.copy()
        for ij,v in y.items():
            w = (z.get(ij,0)+r*v)%prime
            if w:
                z[ij] = w
            else:
                z.pop(ij, None)
        return z
    def mul(x, y):
        z = {}
        for (i,j),u in x.items():
            for (k,l),v in y.items():
                r = i+k+((j+l)//2)*nil
                if r >= n:
                    continue
                key = r,(j+l)%2
                z[key] = (z.get(key,0)+u*v)%prime
        return {ij:v for ij,v in z.items() if v}
    def shift(x,t):
        return {(i+t,j):v for (i,j),v in x.items() if i+t<n}
    one = {(0,0):1}
    def power(x,p):
        y = one
        while p:
            if p%2:
                y = mul(y,x)
            p //= 2
            x = mul(x,x)
        return y
    def inverse(x):
        assert x[(0,0)] == 1
        v = add(one,x,-1)
        z, term = one, one
        while term:
            term = mul(term,v)
            z = add(z,term)
        return z
    def basis_to_rank(mat):
        basis = {}
        for col, i, j in product(range(len(mat[0])), range(n), range(2)):
            vec = {}
            for row, line in enumerate(mat):
                for (k,l),a0 in line[col].items():
                    r = i+k+nil*((l+j)//2)
                    if r<n:
                        vec[row*2*n+2*r+(l+j)%2] = a0
            while vec:
                k = min(vec)
                if k not in basis:
                    coeff = pow(vec[k],-1,prime)
                    basis[k] = {j:(a0*coeff)%prime for j,a0 in vec.items()}
                    break
                vec = add(vec,basis[k],-vec[k])
        return len(basis)

    t = shift(one,L)
    fnum = {}
    for i in range(a):
        fnum = add(fnum, power(t,i),comb(a,i+1))
    ff = mul(fnum,inverse(power(add(one,t),c)))
    x,y = shift(ff,1),shift(add(one,t),b)
    target = mul(power(ff,b),inverse(add(one,t)))
    coeffs = {}
    for degree in range((delta-1)*b):
        j,i = divmod(degree,b)
        if not target.get((degree,0),0):
            continue
        piece = mul(power(y,j),power(x,i))
        val = target[(degree,0)]*pow(piece[(degree,0)],-1,prime)%prime
        coeffs[i,j] = val
        target = add(target,piece,-val)
    assert all(i >= (delta-1)*b for i,j in target)
    def test(N):
        S = add(one,shift(N,b-2+q))
        Y = shift(add(one,shift(S,L)),b)
        D = add(power(Y,a),shift(one,a*b),-1)
        used = 0
        matrix = [[{} for _ in range(width)] for _ in range(width)]
        def term(i, extra=0):
            return mul(power(Y,c*(R-i)+extra),power(D,i))
        for row in range(width):
            stride = min(R,b-used)
            matrix[row][row] = term(stride)
            if row+1<width:
                matrix[row][row+1] = add({},term(0),-1)
            used += stride
        for (i,j), coeff in coeffs.items():
            col, exponent = divmod(i,R)
            matrix[-1][col] = add(matrix[-1][col],term(exponent,j+1),-coeff)
        return basis_to_rank(matrix)
    r0, r1 = test({}), test({(0,1):1})
    assert r0 == 2*(width-1)*(n-c*R*b), (a,m,b,first,nil,width,r0)
    assert r1-r0 == ell+max(0,ell-nil), (a,m,b,first,nil,width,r0,r1,ell)
    return bool(width==1), (delta-q//b)==c+1, r1-r0

if __name__ == '__main__':
    count = single = edge = diff = 0
    for a,m,b in product(range(2,6),range(2,7),range(2,8)):
        for first,nil in product(range(1,m),[1,3,a*b*m]):
            s,e,delta = evaluate(a,m,b,first,nil)
            count += 1
            single += s
            edge += e
            diff += delta
    print("PASS", count, "tests;",single, "width one;",edge,"high edges; total gap",diff)
