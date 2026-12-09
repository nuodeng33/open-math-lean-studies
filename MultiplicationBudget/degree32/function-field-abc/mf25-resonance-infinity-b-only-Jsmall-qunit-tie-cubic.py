from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
D,S,T=load(open('/tmp/mf25-resonance-infinity-b-only-Jsmall-qunit-tie-chart.pkl','rb'))
K=fmpq_mpoly_ctx.get(('A','C','X','u'));A,C,X,u=K.gens()
H=list(map(K.from_dict,D))
F=next(B for B,m in H[1].factor()[1]if B.degrees()[2]==3)
R=H[0].resultant(H[2],'A')
print('eliminate A: degrees',R.degrees(),flush=True)
while not R%u:R=R//u
G=R.resultant(F,'X')
print('eliminate X with exact cubic factor: degrees',G.degrees(),flush=True)
if G:
 while not G%u:G=G//u
 L=K.from_dict({(i,j,k,0):v for (i,j,k,l),v in G.to_dict().items()if not l})
 print('nonzero first u coefficient factors',[(w.degrees(),m,str(w)if w.total_degree()<8 else '')for w,m in L.factor()[1]],flush=True)
 rel=(400*C*X-135*C+7776*X).resultant(16*X**3-40*X**2+35*X-10,'X')
 print('C-projected cubic support',[(str(w),m)for w,m in rel.factor()[1]],flush=True)
 print('joint support',[(str(w),m)for w,m in L.gcd(rel).factor()[1]],flush=True)
dump((F.to_dict(),R.to_dict(),G.to_dict()),open('/tmp/mf25-resonance-infinity-b-only-Jsmall-qunit-tie-cubic.pkl','wb'))
