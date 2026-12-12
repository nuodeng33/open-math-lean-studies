"""Strict dominance. Real shift bounds using only the first six rows."""
from a_uniform_axis import (E,V,v,eps,L,G,p,q,delta,r,t,J,o,sub,lowest,scaleaxis)
import a_quadratic_axis as qa
from a_real_finite_flag import cv,sy,sp


def first():
    dwt={0:3,1:1,3:1,4:2,35:2,36:-1}
    pwt={0:1,1:1,37:1,34:1,36:1}
    h,part=lowest(scaleaxis(4),dwt)
    assert h==4 and lowest(scaleaxis(4),pwt)[0]==1
    assert all(sum(mm[j]*k for j,k in pwt.items())==1 for mm in part.monoms())
    args={0:-p*L*(L**2+3*delta/4),1:(t*(L**2+delta/4)-r*L)/2,4:L**2+delta/2}
    a,b,c=[sub(lowest(scaleaxis(i),dwt)[1],args) for i in (3,4,5)]
    D=delta**2+30*delta*L**2+32*L**4
    assert 4*c==p*D
    assert 4*a==-(2*delta+12*L**2)*r+(6*delta+16*L**2)*L*t-3*(delta+4*L**2)*p
    assert b.subs({35:0,37:0,3:1})==5*t-9*r/2
    hp=qa.residues(qa.a3,[1,2,3,2,4,4,3])
    vals=[sub(pp,{4:L**2+delta/2,2:(J*(L**2+delta/4)-r*L)/2}) for pp in hp]
    a,b,c,f=vals[2:6]
    S=qa.S
    assert 4*a==8*eps*J*L-4*eps*r-eps*S-3*eps*q+(3*delta+4*L**2)*L*q
    assert 4*b==-4*J*eps+(6*delta+16*L**2)*L*J-(2*delta+12*L**2)*r-3*(delta+4*L**2)*q
    assert 4*(f-4*L*a)==-q*D+8*eps*L*r-8*eps*J*(delta+4*L**2)
    assert 4*c.subs({35:0,3:1})==10*eps*r+12*eps*q-18*r-4*q+20*J-16*eps*J
    print("Both weighted axis systems and the shared positive polynomial checked.")


def outer(n):
 # n=1 oversized u at a=1, n=2 oversized w at b=1
 # scale by d=sqrt(delta), J=h; Q=q/(dJ), E=eps*S/(d^4 J) if n=1
 pol=qa.rows if n==1 else [sub(pp,{2:o,5:o,6:(v[21]-p)/4,18:J+3*v[20]*v[21]/4,**{j:r*v[j] for j in range(22,34)}}) for pp in E]
 # weight in (d,rho), r=eps/K*R_15; I=1/K
 a,q0=3-n,39-n
 deg={0:4,a:2,q0:1,3:1,4:2,35:2,34:4}
 pw={0:2 if n==1 else 5,a:5,q0:5,40:5,34:19 if n==1 else 22,**{j:23-j for j in range(7,22)},**{j:34-j for j in range(22,34)}}
 rows=[(0,2),(n,2),(a,4),(3,3),(5,5),(4,5)]
 out=[]
 for i,h in rows:
  def wt(mm,tab):return sum(mm[j]*k for j,k in tab.items())
  want=0 if i==n else 5
  assert all(wt(mm,deg)>=h and wt(mm,pw)>=want for mm in pol[i].monoms())
  def read(j):
   terms={}
   for mm,c0 in pol[i].to_dict().items():
    if wt(mm,deg)==h+j and wt(mm,pw)==want:
     # Cancel J0 and S13bar symbolically after the column changes.
     assert mm[0]+mm[a]+mm[q0]+mm[40]+mm[34]==int(i!=n)
     assert mm[20]==(mm[0]+mm[34] if n==1 else 0)
     terms[mm]=c0
   return cv(V.from_dict(terms).subs({35:1,40:1,20:1}))
  out.append((read(0),read(1)))
 Y,Z,C,B,F=sy[a],sy[4],sy[0],sy[q0],sy[3]
 mats=sp.Matrix(out)
 pt={Y:sp.Rational(1,8),Z:sp.Rational(1,2),C:0,B:0,F:0}
 assert not any(mats[:,0].subs(pt))
 mat=mats[:,0].jacobian([Y,Z,C,B,F]).row_join(mats[:,1]).subs(pt)
 assert mat.det()==(sp.Rational(9,128) if n==1 else sp.Rational(9,32))
 # At d=0, the same center solves all six equations before taking rho=0.
 for i,h in rows:
  val=V.from_dict({mm:c for mm,c in pol[i].to_dict().items() if wt(mm,deg)==h})
  assert not sub(val.subs({0:0,q0:0,3:0,34:0,35:1}),{a:J/8,4:o/2})
 print("Exact d=0 section and full rank, axis",n)


if __name__=="__main__":
 first()
 for n in (1,2):
  outer(n)
