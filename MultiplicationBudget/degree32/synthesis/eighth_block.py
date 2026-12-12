"""Homogeneous slice for the full singular set of the third reflection."""
from eighth_infinity import z,bc,bd,D,C,a,U,M,c,p,r,t,k
from flint import nmod_mpoly_ctx
from sympy import Poly,expand,eye
from quartic_scale_jet import determinant
from functools import reduce

def mix(a0,b0):
    x,j,m,n,f,u,v,d=a0
    y,l,i,o,g,s,h,e=b0
    A=x*z+j;B=y*z+l; L=m*z**2+n*z+f;T=i*z**2+o*z+g
    return expand((x*i+y*m-2*x*y)*z*bd+D*(2*a*A*B+A*(T+s)+B*(L+u))+L*((D+2*a*C+U)*B+C*(T+s)+h)+T*((D+2*a*C+U)*A+C*(L+u)+v))

def build(P=101):
    ctx=nmod_mpoly_ctx.get(('u','c','p'),P)
    u,x,y=ctx.gens()
    one,zero=ctx.constant(1),ctx.constant(0)
    data=(x,y, 2*u**2+3*x*y+5*y**2,7*u**3+11*x**3+13*y**3, 17*u**2+19*x**2+23*y*u)
    def ring(b):
        return sum((int(value)*reduce(lambda e,g:e*g,(X**h for X,h in zip(data,term)),one) for term,value in Poly(b,c,p,r,t,k).terms()),zero)
    mat=[[ring(M[i,j]) for j in range(8)] for i in range(8)]
    det=determinant(mat)
    assert det.degrees()[0]==11
    assert det.total_degree()==11
    pair=[[mix(eye(8)[:,i],eye(8)[:,j]) for j in range(8)]for i in range(8)]
    coeff=[[[ring(pair[i][j].coeff(z,h)) for i in range(8)] for j in range(8)] for h in range(5)]
    high=[mat[h]+[zero,zero] for h in [0,1,2,3,4,7]]
    pivot=[[ring(poly.coeff(z,h)) for poly in [expand(bc+z*bd),bd]] for h in range(5)]

    def block(s0):
        kern=[(-1)**(s0+i)*determinant([[mat[r0][j] for j in range(8) if i!=j]
                         for r0 in range(8) if r0!=s0]) for i in range(8)]
        assert all(sum((b0*v0 for b0,v0 in zip(row,kern)),zero)==(det if j==s0 else zero)
                   for j,row in enumerate(mat))
        low=[[sum((q*e for q,e in zip(col,kern)),zero) for col in sheet]+pv
             for sheet,pv in zip(coeff,pivot)]
        return high+low
    A6,A5,A1=map(block,(6,5,1))
    def minor(A,omit):
        return determinant([row for j,row in enumerate(A) if j!=omit])
    m0,m1,m2=[minor(A,i) for A,i in [(A6,6),(A6,7),(A5,6)]]
    out=None
    for C0,deg in zip([m0,m1,m2],[41,42,39]):
        assert C0.total_degree()==deg and all(sum(e)==deg for e in C0.monoms())
        f=det.resultant(C0,0)
        assert f.total_degree()==11*deg
        out=f if out is None else out.gcd(f)
        print("Minor degree",deg,"resultant degree",f.total_degree(),"remaining gcd degree",out.total_degree())
    assert out==y**6
    restricted=det.subs({2:0,1:1})
    assert restricted.degrees()[0]==11
    H=minor(A1,1).subs({2:0,1:1})
    assert restricted.resultant(H,0)==5
    print("The p=0 axis has no projective point: final resultant 5 mod 101.")


if __name__=='__main__':
    build()
