from pathlib import Path
from pickle import load
from functools import reduce
D=Path(__file__).resolve().parent
src=(D/'mf25-Wzero-z-field-freeze.py').read_text()
exec(src[:src.index('free=argv')])
src=(D/'mf25-Wzero-lowdet-rational-project.py').read_text()
exec(src[src.index('def c(x,j,a):'):src.index('t1=c(H[17]')])
def one(F):
 assert all(k==(0,0,0) for k in F)
 return next(iter(F.values()),Q())
def fac(F):
 assert F
 return sorted((f.degree(),e) for f,e in F.factor()[1])
for free in ('k','h'):
 _,s,H=load(open(f'/tmp/mf25-Wzero-lowdet-rational-high-{free}.pkl','rb'))
 H={n:{i:Q(*map(fmpq_poly,x)) for i,x in P.items() if fmpq_poly(x[0])} for n,P in H.items()}
 H[15]=ad(H[15],{(i,j,k+1):w for (i,j,k),w in H[23].items()})
 assert all(k[1]==0 or k[2]==0 for k in H[15])
 C=one(c(c(H[17],2,0),1,3)); A=one(c(H[17],2,1))
 assert fac(C.n)==[(2,1),(25,1)] and fac(A.n)==[(2,1),(26,1)]
 print(free,'qfast,tfast H17 supports',fac(C.n),fac(A.n),flush=True)
 Fq={n:c(H[n],1,1) for n in (19,23)}
 for n in (18,15):Fq[n]=c(c(H[n],2,0),1,3)
 Ns=[one(pair(Fq[i],Fq[j],0)).n for i,j in [(19,23),(19,18),(19,15),(23,18),(23,15),(18,15)]]
 qa=[one(c(Fq[n],0,k)).n for n in Fq for k in (0,1)]
 qc=fac(reduce(lambda a,b:a.gcd(b),[C.n]+Ns)); qg=fac(reduce(lambda a,b:a.gcd(b),[C.n]+qa))
 assert qc==[(2,1)] and qg==[]
 print(free,'qfast compat',qc,'g free',qg,flush=True)
 F={n:c(H[n],1,1) for n in (19,23)}
 for n in (17,18,15):
  B=c(c(H[n],2,0),1,3); D0={(i,0,1):v for (i,j,k),v in c(H[n],2,1).items()}
  F[n]=ad(B,D0)
 S={n:pair(F[17],V,2) for n,V in F.items() if n!=17}
 N=[one(pair(S[i],S[j],0)).n for i,j in [(19,23),(19,18),(19,15),(23,18),(23,15),(18,15)]]
 allco=[one(c(S[n],0,k)).n for n in S for k in (0,1)]
 tc=fac(reduce(lambda a,b:a.gcd(b),N)); tg=fac(reduce(lambda a,b:a.gcd(b),allco))
 assert tc==[(2,4)] and tg==[(2,1)]
 print(free,'critical compatibility',tc,'g free',tg,flush=True)
