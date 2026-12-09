from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
Z0=load(open('/tmp/mf25-tropical-br-inner-q-window-qzero.pkl','rb'))
K=fmpq_mpoly_ctx.get(('B','U','v','u'));b,U,v,u=K.gens()
Z={n:K.from_dict(F)for n,(e,F)in Z0.items()}
p=(fmpq(-1,6),fmpq(-592,189),0,0)
def cf(F,j,k):return K.from_dict({e[:j]+(0,)+e[j+1:]:w for e,w in F.to_dict().items()if e[j]==k})
def unit_replace(F,G):
 A,B=cf(F,2,0),cf(G,2,0)
 C=A.gcd(B);L=A//C;M=B//C
 R=M*F-L*G; j=0
 while R and not R%v:R=R//v;j+=1
 print('v=0 factors',[(str(f)if f.total_degree()<12 else f.degrees(),m)for f,m in A.factor()[1]],[(str(f)if f.total_degree()<12 else f.degrees(),m)for f,m in B.factor()[1]],flush=True)
 print('normalization',j,'multipliers at center',M(*p),L(*p),'new row gradient at center',[R.derivative(i)(*p)for i in (0,1)],'origin',R(*p),flush=True)
 return R
H=unit_replace(Z['H18r'],Z['H19'])
S=unit_replace(Z['S'],Z['T'])
