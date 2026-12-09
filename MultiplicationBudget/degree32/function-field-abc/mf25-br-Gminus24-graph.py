from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import factorial
ctx.threads=1
D=load(open('/tmp/mf25-tropical-br-Gminus24-groups.pkl','rb'))
R=load(open('/tmp/mf25-tropical-br-Gminus24-repivot.pkl','rb'))
K=fmpq_mpoly_ctx.get(('G','V','h','z'));G,V,h,z=K.gens()
G0=fmpq(-1,24);V0=fmpq(3)
def ev(F):
  out={}
  for (i,j,k,l),w in F.to_dict().items():
    if not k:out[0,0,0,l]=out.get((0,0,0,l),0)+w*G0**i*V0**j
  return K.from_dict(out)
def jets(F,axes):return [ev(F.derivative(i))for i in axes]
def fac(F):return (str(F.factor()[0]),[(str(g),e)for g,e in F.factor()[1]]) if F else 'zero'
P={k:K.from_dict(F)for k,(e,F)in D['unit'].items()}
S,T,A=P['s0'],P['guard'],P['qpivot']
E,_,M=R['unit'][(2,'s0')];E=K.from_dict(E)
assert not ev(S) and not ev(E) and not ev(A)
s,t,h0=jets(S,[0,1,2]);a,b,h1=jets(E,[0,1,2]);det=s*b-t*a
G1=t*h1-b*h0;V1=a*h0-s*h1
print('G1',fac(G1),'V1',fac(V1),'den',fac(det),flush=True)
a,b,c=jets(A,[0,1,2]);jet=det*c+a*G1+b*V1
print('first qpivot jet numerator',fac(jet),flush=True)
# second derivative numerator of F evaluated along graph up to first derivative,
# scaled by det^2, excluding acceleration.
def q(F):
  d=[G1,V1,det]
  return sum((ev(F.derivative(i).derivative(j))*d[i]*d[j]for i in range(3)for j in range(3)),K.constant(0))
if not jet:
  a,b,_=jets(E,[0,1,2])
  G2=t*q(E)-b*q(S);V2=a*q(S)-s*q(E)
  a,b,_=jets(A,[0,1,2])
  jet=det*q(A)+a*G2+b*V2
  print('second qpivot jet numerator',fac(jet),flush=True)
print('high det',fac(jets(P['19'],[0])[0]*jets(P['18'],[1])[0]-jets(P['19'],[1])[0]*jets(P['18'],[0])[0]),flush=True)
