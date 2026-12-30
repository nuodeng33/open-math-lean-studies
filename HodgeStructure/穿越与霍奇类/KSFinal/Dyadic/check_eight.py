"""Exact eightfold example and finite cross-checks of the dyadic character quotient."""
from collections import Counter
from itertools import product

# Counts in the order 1, 5, 7, 3.
BRANCH = ((10, 2, 4, 0), (4, 8, 4, 0), (0, 0, 6, 10))
LABELS = (1, 5, 7, 3)


def weights(row):
    assert sum(row) == 16
    assert sum(x*y for x, y in zip(LABELS, row)) % 8 == 0
    out = []
    for v in (1, 5, 2, 4):
        w = sum(x*(8-2*((v*y) % 8)) for x, y in zip(row, LABELS))
        assert w % 8 == 0 and abs(w//8) <= 10
        out.append(w//8)
    assert abs(out[0]) != abs(out[1])
    return tuple(out)


def legal(rows):
    U = [a+b+2*c for a,b,c in rows]
    V = [a-b for a,b,c in rows]
    return (U[0]+U[1]==2*U[2]) and (V[0]+V[2]==2*V[1])


def build(rows):
    # All charged coordinates with index 1 are allocated to the 01 term.
    # Those with index 2 are allocated to the 02 term.
    assert legal(rows)
    a1,b1,c1 = rows[1]
    a2,b2,c2 = rows[2]
    assert (a1-b1)%2 == (a2-b2)%2 == 0
    u1,v1 = (a1+b1)//2+c1, (a1-b1)//2
    c0 = rows[0][2]
    p = ((-u1+2*v1-c0, -u1-2*v1-c0, c0), rows[1], (0,0,0))
    q = tuple(tuple(x-y for x,y in zip(a,b)) for a,b in zip(rows,p))
    assert p[2] == q[1] == (0,0,0)
    assert legal(p) and legal(q)
    return p,q


def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return out


def power(r,k):
    a=[1]
    for _ in range(k):
        a=mul(a,[1]*(r+1))
    return a


def example(whole):
    choices=list(product((-1,0,1),(-1,0,1),(-1,0,1) if whole else (0,)))
    W=list(map(weights,BRANCH))
    print("Hodge differences",W)
    assert W == [(4,0,4,0),(-2,6,4,0),(-2,-6,-8,0)]
    labels=9 if whole else 6
    total=147 if whole else 84
    counts=[Counter(), Counter()]
    dim=[[0]*(total+1) for _ in range(2)]
    for rows in product(choices,repeat=3):
        d1=sum(a*v+b*w+c*z for (a,b,c),(v,w,z,_) in zip(rows,W))
        d5=sum(a*w+b*v+c*z for (a,b,c),(v,w,z,_) in zip(rows,W))
        assert legal(rows)==(d1==d5==0)
        if not legal(rows):
            continue
        residue=(rows[2][0]+rows[2][1])%2
        assert all((a+b)%2 == residue for a,b,c in rows)
        if not residue:
            build(rows)
        num=sum(abs(i) for row in rows for i in row)
        counts[residue][num]+=1
        pol=power(14,labels-num)
        if whole:
            pol=mul(pol,power(7,3))
        for k,z in enumerate(pol):
            dim[residue][k+7*num]+=z
    assert dim[1][:21]==[0]*21 and dim[1][21]==4
    assert all(d==d[::-1] for d in dim)
    print("full Jacobians" if whole else "primitive only", counts)
    print("proper and omitted totals", [sum(v) for v in dim], "first", [v[21] for v in dim])


def dyadic(a):
    h=2**a
    M=4*h
    units={pow(5,j,M):j for j in range(h)}
    assert len(units)==h and all(x%4==1 for x in units)
    def charge(v):
        p=[0]*h
        if v!=M//2:
            u=v
            g=1
            while u%2==0:
                u//=2
                g*=2
            L=M//g
            sign=1 if u%4==1 else -1
            for z,j in units.items():
                if z%L==(sign*u)%L:
                    p[j]=sign
            assert sum(map(abs,p))==g
        return p,int(v%2==0)
    c={i:charge(i) for i in range(1,M)}
    def check(block):
        assert sum(block)%M==0
        assert all(sum(c[i][0][j] for i in block)==0 for j in range(h))
        assert sum(c[i][1] for i in block)%2==0
    for i in range(1,M):
        check([i,M-i])
        if i!=M//2:
            Q=(i,(i+M//2)%M,(-2*i)%M,M//2)
            check(Q)
            assert all(sum((v*x)%M for x in Q)==2*M for v in range(1,M,2))
    for s in range(a+1):
        q=2**s
        folded=[sum(M-2*pow(5,j,M) for j in range(b,h,q)) for b in range(q)]
        assert folded==[(h//q)*(4*q-2*pow(5,b,4*q)) for b in range(q)]
        assert folded[0] and len(set(folded))==q


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Do not use -O")
    for a in range(8):
        dyadic(a)
    example(False)
    example(True)
    print("All integer checks passed.")
