"""Coefficientwise exact constraints for p=1, 1<odd order<3 and faster t."""
from pathlib import Path
src=Path(__file__).with_name('outer-beta3-exact-high-weights.py').read_text()
exec(src[:src.index('for n,expr in H.items():')])

A,a,h,l,k,v,j=symbols('A a h l k v j')
data={2:(a,2,0),3:(h,0,1),4:(1,0,0),6:(l,2,0),
      7:(k,0,1),8:(symbols('r'),0,0),9:(v,2,1),
      10:(j,2,0),11:(symbols('J0'),3,0),12:(symbols('b'),0,0)}
conv={d[i]:data[i] for i in data}
conv.update({Y[i]:(A if i==2 else symbols(f'Y{i}'),i,0) for i in range(2,13)})
inputs=[d[i] for i in data]+[Y[i] for i in range(2,13)]
out={}
for n,weight in [(23,(2,1)),(19,(2,1)),(15,(2,1)),(18,(2,0)),(17,(0,1))]:
    P=Poly(H[n].subs(d[5],D7exact),q,t)
    for mon,coeff in P.terms():
        if not coeff: continue
        leading=0
        for powers,c in Poly(coeff,*inputs).terms():
            if not c: continue
            const=sum(conv[z][1]*e for z,e in zip(inputs,powers))
            odd=sum(conv[z][2]*e for z,e in zip(inputs,powers))
            assert const+odd>=sum(weight) and const+3*odd>=weight[0]+3*weight[1], (n,mon,powers)
            if (const,odd)==weight:
                for z,e in zip(inputs,powers):
                    c*=conv[z][0]**e
                leading+=c
        out[n,mon]=expand(leading)
q1,t1,c0=(1,0),(0,1),(0,0)
assert out[17,t1]==6*h+3*k
assert out[18,t1]==-3*A+6*a+3*l
M={k:-2*h,l:A-2*a,v:h*(10*a-4*A)}
assert expand(out[15,t1].subs({k:-2*h,l:A-2*a})-3*(v-h*(10*a-4*A)))==0
assert expand(out[23,q1]+10*h*(-3*A+8*a))==0
for n,ans in [(23,-10*h*(-3*A+8*a)*(q-1)),(19,-5*h*(-3*A+8*a)*(2*q-1))]:
    assert expand((out[n,q1]*q+out[n,c0]).subs(M)-ans)==0
print('H17/H18/H15 t slopes pin k,l,v; higher terms ruled out at both weight endpoints.')
print('H23/H19 after substitution are -10*h*(8*a-3*A)*(q-1), -5*h*(8*a-3*A)*(2*q-1).')
