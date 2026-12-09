import sympy as S
from pickle import load
f,d,H=load(open('/tmp/mf25-resonance-cubic-high-reduce.pkl','rb'))
A,F,U,h,k=S.symbols('A F U h k')
def homo(x,vs,v):
 return {sum(e) for e,c in S.Poly(x,*vs).terms()}=={v}
assert homo(d,(h,k,U),2)
for n in (23,19,18,17):
 x=H[n]
 assert x and x.coeff(A)==0 and not x.has(A)
 assert homo(x,(F,),0 if n==17 else 1)
 degrees={sum(m) for m,c in S.Poly(x,h,k,U).terms()}
 assert len(degrees)==1
 print(n,'homogeneous h,k,U degree',next(iter(degrees)),flush=True)
