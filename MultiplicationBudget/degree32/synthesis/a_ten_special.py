"""Degree 49 and the positive-scale index for the fixed slope."""
from a_ten_limits import *
special=system(True)

wt=(1,0,2,1)
def ww(y):return sum(int(i)*j for i,j in zip(y,wt))
def slices(poly):
 n=max(map(ww,poly.monoms()))
 return [ctx.from_dict({m:f for m,f in poly.to_dict().items() if ww(m)==n-i}).subs({3:1}) for i in range(4)]
def lifted(pt):
 terms=[slices(g.subs(pt)) for g in special]
 A,B=terms[0][0],terms[1][0]
 d0=fmpq(pt[19],pt[5])
 a0,c0=-2*d0,d0**2
 ca={0:a0,2:c0}
 jac=[g.derivative(i).subs(ca) for g in [A,B] for i in [0,2]]
 x,y,z,w=jac
 det=x*w-y*z
 aa,cc=one*a0,one*c0
 def res(g,i):
  args=list(ctx.gens())
  args[0]=aa;args[2]=cc
  return sum((ctx.from_dict({m:n for m,n in ff.compose(*args).to_dict().items() if m[3]==i-k}).subs({3:1}) for k,ff in enumerate(g[:i+1])),0*one)
 for i in [1,2,3]:
  l,r=[res(g,i) for g in terms[:2]]
  aa+=((y*r-w*l)//det)*v**i
  cc+=((z*l-x*r)//det)*v**i
  assert not any(res(g,i) for g in terms[:2])
 sq=[one]
 for i in range(1,10):
    sq.append((S[i].subs(pt)-sum((sq[j]*sq[i-j] for j in range(1,i)),0*one))/2)
 assert not any(res(terms[2],i) for i in range(3))
 assert res(terms[2],3)==-sq[9]
 print("The exceptional branch has the exact coefficient A/2 in normalized variables.")

def check():
 fs=[init(f,(1,0,2,0),{3:1,5:1}) for f in special]
 assert not sp.resultant(fs[0].subs(X,1),fs[1].subs(X,1),Z)==0
 assert fs[0].subs({X:0,Z:1})!=0
 assert special[2].subs({3:0})==q/8
 for k in (3,1):
    F0,H0,I0=[init(f,(1,0,2,k),{3:1,5:1,19:1,20:1}) for f in special]
    J0=sp.Matrix([F0,H0]).jacobian([X,Z]).det()
    seq=sp.subresultants(F0,H0,Z)
    g0=sp.Poly(seq[-1],X,domain=sp.QQ).monic()
    sol=sp.cancel(-seq[-2].coeff(Z,0)/seq[-2].coeff(Z,1))
    D=sp.Poly((-5*X**6-32*X**3+16) if k==3 else
              59*X**3+202*X**2+237*X+90,X,domain=sp.QQ).monic()
    assert g0==(D if k==3 else D*sp.Poly(X**6*(X+2),X,domain=sp.QQ))
    g=pp(D.as_expr(),X)
    assert g.gcd(g.derivative()).degree()==0
    def at(y):
        n,d=sp.cancel(y.subs(Z,sol)).as_numer_denom()
        r0,u0,_=pp(d,X).xgcd(g)
        assert not r0.degree()
        return (pp(n,X)*u0/r0[0])%g
    assert not at(F0) and not at(H0)
    if k==3:
        assert I0==-sp.S(1)/16 and idx(g,1)==idx(g,at(J0))==2
    else:
        assert idx(g,1)==idx(g,-at(J0))==idx(g,at(I0))==1
        assert not any(z0.subs({X:-2,Z:1}) for z0 in (F0,H0,I0))
        assert J0.subs({X:-2,Z:1})==sp.S(1)/16
 assert 10*2+6*2+3*5+2==49
 print("Six, three and one. All centers, signs and limits verified.")
 lifted({5:1,19:1})


if __name__=="__main__":
 check()
