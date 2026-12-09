"""Exact H15/H17 compatibility at class-one order one."""
from pathlib import Path
src=Path(__file__).with_name('outer-beta3-exact-high-weights.py').read_text()
exec(src[:src.index('for n,expr in H.items():')])
A,a,h,p,l,k,r,v,j,J0,b,E=symbols('A a h p l k r v j J0 b eta')
data={2:(a,2),3:(h,1),4:(p,0),6:(l,2),7:(k,1),8:(r,0),
      9:(v,3),10:(j,2),11:(J0,3),12:(b,0)}
change={d[i]:z*E**w for i,(z,w) in data.items()}
change.update({Y[i]:(A if i==2 else symbols(f'Y{i}'))*E**i for i in range(2,13)})
out={}
for n,w in [(23,3),(19,3),(18,2),(17,1),(15,3)]:
    P=Poly(H[n].subs(d[5],D7exact),q,t)
    for mon,Cij in P.terms():
        V=Poly(Cij.xreplace(change),E)
        assert all(i>=w for (i,),c in V.terms() if c), (n,mon)
        out[n,mon]=V.coeff_monomial(E**w)
Q,Q3,T=(1,0),(3,0),(0,1)
assert out[17,Q3]==-64*h and out[17,T]==3*(2*h*p+k)
assert out[18,Q3]==-64*a+24*A and out[18,T]==3*(-A*p+2*a*p+h*h+l)
assert expand(out[23,Q]+10*h*(-3*A+8*a))==0
s={a:3*A/8,l:p*A/4-h*h}
assert expand(out[19,Q].subs(s)-2*(v-A*k/8-15*h**3))==0
s[v]=A*k/8+15*h**3
assert expand(out[15,Q3].subs(s)-A*out[17,Q3]/2)==0
assert expand(out[15,T].subs(s)-A*out[17,T]/2-40*h**3)==0
print('Exact coefficientwise bounds, including all frozen high slots, verified.')
print('After H23,H18,H19, the H15-minus-(A/2)H17 leading q-cubic cancels; t slope is 40*h^3.')
from sympy import resultant
s={k:-2*p*h,l:p*(A-2*a)-h*h,v:p*(10*a-4*A)*h+5*h**3/3}
eq=[expand((out[n,Q]*q+out[n,(0,0)]).subs(s)) for n in (23,19)]
assert expand((out[15,T]).subs(s))==0
assert expand(resultant(*eq,a)-1600*h**4*(3*p**2-6*p*q+4*q**2)/3)==0
assert expand(eq[0].subs({p:0,q:0})-40*h**3/3)==0
print('For integral q at a faster t-pole, characteristic-zero resultant forces 4*q^2-6*p*q+3*p^2; at p=0, q=0 the first affine equation is 40*h^3/3.')
