"""Thirty critical points. Check a rank minor of the adjoint space at one sextic modulo 5."""
from functools import cache
p=5
# f = 1+x^6+y^6+x^3 y^2+x y^3.
# f_y = y^5+2 x^3 y+3 x y^2 mod 5.
# f-y f_y = 1+x^6-x^3 y^2-2 x y^3 mod 5.
# Thus x^6= -1+x^3 y^2+2 x y^3, y^5= -2 x^3 y-3 x y^2.
@cache
def normal(i,j):
    if i>=6:
        U=normal(i-6,j)
        V=normal(i-3,j+2)
        W=normal(i-5,j+3)
        return tuple((-u+v+2*w)%p for u,v,w in zip(U,V,W))
    if j>=5:
        U=normal(i+3,j-4)
        V=normal(i+1,j-3)
        return tuple((-2*u-3*v)%p for u,v in zip(U,V))
    return tuple(int(5*i+j==t) for t in range(30))

def check(a,b):
    rows=[list(normal(i,0)) for i in range(a)]+[list(normal(i,1)) for i in range(b)]
    assert a+b==30
    det=1
    for i in range(30):
        k=next((k for k in range(i,30) if rows[k][i]),None)
        if k is None: return 0
        if k!=i:
            rows[i],rows[k]=rows[k],rows[i]
            det=-det
        z=rows[i][i]
        det=det*z%p
        for k in range(i+1,30):
            a=rows[k][i]*pow(z,-1,p)
            rows[k]=[(u-a*v)%p for u,v in zip(rows[k],rows[i])]
    return det

det=check(15,15)
if det!=1:
    raise ValueError(det)
print('adjoint 30x30 determinant mod 5 =',det)
