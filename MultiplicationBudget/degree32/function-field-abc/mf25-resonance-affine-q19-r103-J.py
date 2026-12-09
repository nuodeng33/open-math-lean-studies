"""Exact J-polynomial coefficients at the odd r103 q19 support."""
from flint import fmpq_poly,ctx, fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from pickle import load,dump
ctx.threads=1
_,G0,Z0=load(open('/tmp/mf25-resonance-one-parameter-common-zero.pkl','rb'))
fr,H,_,_,_=next(t for t in load(open('/tmp/mf25-resonance-affine-q19-off-curve-odd-fibers-1-3-19-55-61-103.pkl','rb')) if len(t[0])==104)
R=fmpq_poly(fr); b=-fmpq_poly(H[0])
def exact(V):
 D={}
 for e,a in V.items():
  assert not any(e[3:])
  D.setdefault(e[2],{}).setdefault(e[0],{})[e[1]]=a
 C=[]
 for j in range(max(D)+1):
  d=D.get(j,{})
  A=[]
  for i in range(max(d,default=0)+1):
   g=d.get(i,{})
   A.append(fmpq_poly([g.get(k,0) for k in range(max(g,default=0)+1)])%R)
  w=fmpq_poly()
  for a in reversed(A):w=(w*b+a)%R
  C.append(w)
 while C and not C[-1]:C.pop()
 return C
Z={}
for k in (19,18,15,'freeze'):
 Z[k]=exact(Z0[k]);print('exact effective J degree',k,len(Z[k])-1,flush=True)
Z['G']=exact(G0);print('exact effective J degree G',len(Z['G'])-1,flush=True)
dump((fr,{k:[list(q) for q in v] for k,v in Z.items()}),open('/tmp/mf25-resonance-affine-freeze-both-coeff-r103-q19-J.pkl','wb'))
for p in (65537,65539,65543,65551,65557):
 U=fmpz_mod_poly_ctx(p)
 def cv(L):return U([int(a.numerator)*pow(int(a.denominator),-1,p)%p for a in L])
 try:
  mod=cv(fr).monic()
  if mod.degree()!=103:continue
  M={k:[cv(list(z)) for z in row] for k,row in Z.items()}
 except ValueError:continue
 for q,m in mod.factor()[1]:
  if m!=1:continue
  E=fq_default_ctx(modulus=q,fq_type='FQ_NMOD'); B=fq_default_poly_ctx(E)
  def rr(L):return B([E([int(x) for x in v%q]) for v in L])
  N={k:rr(v) for k,v in M.items()}
  if any(X.degree()!=len(M[k])-1 for k,X in N.items()):continue
  g=N[19].gcd(N[18]).gcd(N[15]).gcd(N['freeze']);h=g.gcd(N['G'])
  print('good prime/subfield degree and raw/guard gcd degrees',p,q.degree(),g.degree(),h.degree(),flush=True)
