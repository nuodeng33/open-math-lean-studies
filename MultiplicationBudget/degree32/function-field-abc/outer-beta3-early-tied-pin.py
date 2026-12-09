"""Tied-rate initial coefficient compatibility and exceptional low pivot."""
from pathlib import Path
from pickle import load
from functools import reduce
src=Path(__file__).with_name('outer-beta3-early-t-pin.py').read_text()
src=src[:src.index('q1,t1,c0=')].replace("A,a,h,l,k,v,j=symbols('A a h l k v j')",
                                          "A,a,h,l,k,v,j,p=symbols('A a h l k v j p')")
src=src.replace('4:(1,0,0)', '4:(p,0,0)')
# Load the exact high-recursion prelude specified by the source and replay its checks.
exec(src)
q1,q3,t1=(1,0),(3,0),(0,1)
assert out[17,q3]==-64*h and out[17,t1]==6*h*p+3*k
assert out[18,q3]==-64*a+24*A and out[18,t1]==-3*A*p+6*a*p+3*l
assert expand(out[23,q1]+10*h*(-3*A+8*a))==0
S={a:3*A/8,l:p*A/4}
assert expand(out[19,q1].subs(S)-2*(v-A*k/8))==0
S[v]=A*k/8
assert expand(out[15,q3].subs(S)-A*out[17,q3]/2)==0
assert expand(out[15,t1].subs(S)-A*out[17,t1]/2)==0
print('Tied H23/H18/H19 pin the same coefficients as faster t; H15 is dependent at this order.')
names,low,high,R10=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
V={n:symbols(n) for n in names}
from sympy import Rational
def expr(D):
    return expand(sum(Rational(str(c))*reduce(lambda a,z:a*z,(V[n]**int(j) for n,j in zip(names,e) if j),1) for e,c in D.items()))
r,b,i=map(V.get,('r','b','i'))
S.update({V['u']:A*h/4,V['F']:0,V['U']:0,V['J0']:0,V['nu']:0})
R={n:expand(expr(low[n]).subs(S)) for n in (6,9,5,11,7,3,'prefix')}
assert expand(R[6]-(A*r-8*i)*(4*b*p+p**4-6*p*p*r+3*r*r)/8)==0
assert expand(R[11]+3*(A*r-8*i)*(2*h*p*p-h*r-k*p)/4)==0
assert expand(R[7].subs(i,A*r/8)-A*R[9]/4)==0
assert expand(R[3].subs(i,A*r/8)-A*R[5]/8)==0
assert R['prefix']==0
diff=expand(R[7]-A*R[9]/4).coeff(i)
assert expand(diff.subs({p:0,r:0})+4*b*h)==0
M={p:1,b:-(1-6*r+3*r*r)/4,k:(2-r)*h}
assert expand(diff.subs(M)-3*h*(3*r*r-4*r+3))==0
print('Low i-pivot failure forces the irreducible quadratic 3*r^2-4*r+3 on p1, and is empty on p0.')
from sympy import resultant
w=symbols('w')
P=resultant(R[9].subs({p:1,h:1,k:w}), R[5].subs({p:1,h:1,k:w}),b)
assert expand(P+2*(r+3*w*w-2*w)*(3*r**3-6*r*r+9*r-4))==0
print('p1 residual support factors into the cubic and the rational graph r=2*w-3*w^2.')
