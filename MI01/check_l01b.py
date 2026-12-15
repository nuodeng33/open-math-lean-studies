"""L01b: two independent exact examples, not solutions of full Euler conditions."""
from fractions import Fraction as F


def tr(a):
    return tuple(zip(*a))


def mul(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(u,v,strict=True))
                       for v in tr(b)) for u in a)


def rank(a):
    c = [list(map(F,row)) for row in a]
    r = 0
    for col in range(len(c[0])):
        i = next((i for i in range(r,len(c)) if c[i][col]),None)
        if i is None:
            continue
        c[i],c[r] = c[r],c[i]
        for j in range(r+1,len(c)):
            scale = c[j][col]/c[r][col]
            c[j] = [x-scale*y for x,y in zip(c[j],c[r])]
        r += 1
    return r


# m=2,n=3,d=1. Conditional means M=1, N=(2,3)^T,
# both Schur diagonals identities. Embed the contraction via explicit Gram rows.
for u,v,w in [(0,0,1),(1,0,0),(-1,0,0),(F(3,5),F(4,5),0)]:
    assert u*u+v*v+w*w == 1
    rows=((-1,0,0,0),(1,u,v,w),(1,0,0,0),(2,1,0,0),(3,0,1,0))
    g=mul(rows,tr(rows))
    assert tuple(r[:2] for r in g[:2]) == ((1,-1),(-1,2))
    assert tuple(r[2:] for r in g[2:]) == ((1,2,3),(2,5,6),(3,6,10))
    assert g[1][3:] == (2+u,3+v)
    assert all(x+y==0 for x,y in zip(g[0],g[2]))
    assert rank(g) == (4 if w else 3)
print("fixed whole marginals, null vector and Schur rank: OK")

# A separate graph with F=[(-1,0,0),(0,1,0)], L=diag(-1,1).
# M=[I;-F*] L [I,-F], Z=M+2I, stationary column [F;I].
G=((1,0),(0,1),(1,0),(0,-1),(0,0))
L=((-1,0),(0,1))
M=mul(mul(G,L),tr(G))
Z=tuple(tuple(x+2*(i==j) for j,x in enumerate(row)) for i,row in enumerate(M))
assert rank(Z)==4 and all(x+y==0 for x,y in zip(Z[0],Z[2]))
assert tuple(r[2:] for r in Z[:2]) == ((-1,0,0),(0,-1,0))
col=((-1,0,0),(0,1,0),(1,0,0),(0,1,0),(0,0,1))
assert all(x==0 for row in mul(M,col) for x in row)
# Restricted to x1 = -y1, only (x2-y2)^2 survives in the quadratic form.
H=((1,0,0,0),(0,1,0,0),(-1,0,0,0),(0,0,1,0),(0,0,0,1))
assert mul(mul(tr(H),M),H)==mul(((0,),(1,),(-1,),(0,)),((0,1,-1,0),))
print("indefinite full L, semidefinite support compression: OK")
