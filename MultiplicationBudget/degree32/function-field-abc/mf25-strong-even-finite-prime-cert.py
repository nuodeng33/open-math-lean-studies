"""Modular witnesses for emptiness of characteristic-zero b fibers.
Checks prime degree of the irreducible r polynomial and at least one
preserved b leading coefficient, so a genuine b would be integral."""
from pathlib import Path
from pickle import load,dump
from flint import fmpz_poly,fmpz,fmpz_mod_poly_ctx,nmod_poly,fq_default_ctx,fq_default_poly_ctx,ctx
from sys import set_int_max_str_digits
ctx.threads=1
set_int_max_str_digits(50000)
w=Path('/tmp'); root=w/'mf25-strong-even-crt'
raw=fmpz_poly(list(map(int,(root/'final-gcd.txt').read_text().split())))
cache=root/'r-complete-factor.pkl'
if cache.exists(): groups=[(fmpz_poly(x),k) for x,k in load(cache.open('rb'))]
else:
 groups=[]
 for p,k in raw.factor_squarefree()[1]:
  print('factor exact block',p.degree(),k,flush=True)
  ff=p.factor()[1]
  assert all(e==1 for f,e in ff)
  groups.extend((f,k) for f,e in ff)
  print('irreducible degrees',[(f.degree(),k) for f,e in ff],flush=True)
 dump([(list(map(int,f.coeffs())),k) for f,k in groups],cache.open('wb'))
pol=load((w/'mf25-strong-even-qt-normal-polys.pkl').open('rb'))
G=load((w/'mf25-p1-guards.pkl').open('rb'))[:2]
U,V,T,J=load((w/'mf25-strong-even-qt-exceptional-polys.pkl').open('rb'))
G=[*G,U,T]
def co(z,p):
 d=int(max(i for i,j in z)); cs=[{} for j in range(d+1)]
 for (i,j),a in z.items():
  cs[int(i)][int(j)]=int(a.numerator)*pow(int(a.denominator),-1,p)%p
 return [nmod_poly([a.get(j,0) for j in range(max(a,default=-1)+1)],p) for a in cs]
done=set()
for p in [65537,65539]:
 if not fmpz(p).is_prime():continue
 try: Ps=[co(z,p) for z in pol]; Gs=[co(z,p) for z in G]
 except ValueError:continue
 M=fmpz_mod_poly_ctx(p)
 for idx,(f,k) in enumerate(groups):
  if idx in done or f.degree()%2==0:continue
  T=nmod_poly([int(a)%p for a in f.coeffs()],p)
  if T.degree()!=f.degree() or T.gcd(T.derivative()).degree()!=0:continue
  profiles=[]
  for Q,e in T.factor()[1]:
   K=fq_default_ctx(modulus=M([int(a) for a in Q.coeffs()]),fq_type='FQ_NMOD')
   R=fq_default_poly_ctx(K)
   def spec(F):return R([K([int(a) for a in (z%Q).coeffs()]) for z in F])
   U=list(map(spec,Ps)); V=list(map(spec,Gs))
   h=U[0].gcd(U[1]).gcd(U[2])
   rawdegree=h.degree(); keep=any(z.degree()==len(z0)-1 for z,z0 in zip(U,Ps))
   menu=[]
   if h:
    orig=h
    menu=[(orig.gcd(a).degree(),orig.gcd(a.derivative()).degree()) for a in V]
    for a in V:
     if not a:h=R([1]);break
     while (d:=h.gcd(a)).degree()>0:h=h//d
   profiles.append((Q.degree(),rawdegree,h.degree(),keep,menu))
   if rawdegree==0 and keep:
    print('CERTIFIED EMPTY factor',idx,'r degree',f.degree(),'multiplicity',k,'prime',p,'mod factor',Q.degree(),flush=True)
    done.add(idx);break
  if idx not in done:print('fiber probe',idx,'degree',f.degree(),'mult',k,'prime',p,profiles,flush=True)
 print('remaining exact factors',[(i,f.degree(),k) for i,(f,k) in enumerate(groups) if i not in done],flush=True)
 if len(done)==len(groups):break
(root/'prime-empty-indices.txt').write_text(' '.join(map(str,sorted(done)))+'\n')
