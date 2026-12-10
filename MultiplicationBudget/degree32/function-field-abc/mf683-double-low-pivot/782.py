import pickle
from flint import fmpz_mpoly_ctx,fmpq_poly as P,fmpq
C=fmpz_mpoly_ctx.get(('r','b'))
_,_,R,_=pickle.load(open('mf778-d0-d1-off-common-resultant.pkl','rb'))
H=next(x for x,e in C.from_dict(R).factor()[1] if x.degrees()[0]==7)
T=P([fmpq(H.to_dict().get((i,0),0)) for i in range(8)])
t=P([0,1]);b=3*t-2;z=P([])
def eval(E):return sum((fmpq(int(c))*(t**i%T)*(b**j%T) for (i,j),c in E.items()),z)%T
for it in (0,1):
 Y,G=pickle.load(open('mf773-d0-alt-023-t'+str(it)+'.pkl','rb'))
 g0=eval(G)
 ps=[eval(q) for q in Y]
 print('r7 b=3r−2, alt023 pivot',it,'guard nonzero',bool(g0),'true row residual degrees',[p.degree() for p in ps],flush=True)
 assert not g0 or any(ps)
print('R7_OFF_COMMON_D0_D1_EXCLUDED',flush=True)
