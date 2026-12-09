from pickle import load,dump
from flint import fmpq_poly,fmpq,ctx
ctx.threads=1
_,J1,J0,_,_=load(open('/tmp/mf25-resonance-compact-W-slope-and-constant-loss.pkl','rb'))
z=fmpq_poly([0,1])
rn=(1-z*z)/3
bn=z**5-11*z**4+10*z**3-26*z*z+4*z-2;bd=18*(z*z-z+4)
def P(D):
 assert not any(i or j for k,i,j in D)
 return fmpq_poly([D.get((k,0,0),0)for k in range(1+max(k for k,i,j in D))])
a,b=P(J1),-P(J0)
def first(x,y):
 dx,dy=x.degree(),y.degree(); base=x[dx]/y[dy]
 t=(x[dx-1]-base*y[dy-1])/y[dy] if min(dx,dy)>0 else 0
 return dx-dy,base,t
u0,u1=first(bn**2,bd**2*rn**3)[1:]
A0,A1=first(b*bn**3,a*bd**3*rn**3)[1:]
print('W graph alpha degree and Laurent coefficients in z^-1',first(bn,bd*rn),flush=True)
print('W graph U and A in z^-1',u0,u1,A0,A1,flush=True)
assert u0==fmpq(-1,12) and A0==fmpq(1,192)
assert u1/(-6)==fmpq(-5,18) and A1/(-6)==fmpq(1,36)
print('first-order centers exactly equal W/J rational graph at z infinity',flush=True)
dump([list(x)for x in (rn,bn,bd,b,a)],open('/tmp/mf25-tropical-ratio32-moving-W-graph.pkl','wb'))
