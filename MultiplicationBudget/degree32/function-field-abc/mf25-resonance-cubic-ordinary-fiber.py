from pathlib import Path
s=Path(__file__).with_name('mf25-resonance-cubic-ordinary-norm.py').read_text()
exec(s[:s.index('P,Q=sat')])
R,T=load(open('/tmp/mf25-resonance-cubic-ordinary-norm.pkl','rb'))
assert len(T)==1 and T[0][0].degree()==1
L,m=T[0]
cc=L.rep.to_list()
k0=K.convert(-cc[1]/cc[0])
def sp(E):
 d={}
 for (i,j),v in E.rep.to_dict().items():d[(i,)]=d.get((i,),K.zero)+v*k0**j
 return S.Poly.from_dict(d,(h,),domain=K)
HH=sp(P).gcd(sp(Q))
sub=sat(HH,sp(G))
print('exact k support',K.to_sympy(k0),'order',m,flush=True)
print('h-gcd degree before/after guard',HH.degree(),sub.degree(),flush=True)
print('h-gcd factor profile',[(g.degree(),e) for g,e in HH.factor_list()[1]],flush=True)
assert sub.degree()==0
