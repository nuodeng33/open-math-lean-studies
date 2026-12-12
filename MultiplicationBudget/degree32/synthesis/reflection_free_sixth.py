"""F=1, t and c integral. Two projective odd-direction tests over Q."""
from heapq import heappush, heappop
from reflection_free_rows import rows, fmpq_mpoly_ctx

ring=fmpq_mpoly_ctx.get(('w','b','d','f','g','x','t','u','c','s','r'))
a,b,d,f,g,x,t,u,c,s,r=ring.gens()
Z0=ring.constant(0)
O=ring.constant(1)
Y=[Z0]*32+[O]
Y[29]=a
D,C8,eqs=rows(Y,Z0,b,d,O,g,x,t,u,c,s,r)


def jet(pp):
    return ring.from_dict({m:cc for m,cc in pp.to_dict().items()
                           if m[0]+m[1]+m[4]+m[10]<=1})


assert jet(eqs[0])==2*g/3
assert jet(eqs[3]).subs({4:0})-(3*b-a)*jet(eqs[1]) == (
    (3*a-8*b)*(15*d*d+15*d*x-3*s*x+5*x*x)/3)
assert jet(eqs[2]-g*eqs[1]).derivative(5).derivative(5).derivative(5)==6*(3*a-8*b)


# If r is larger than the high odd scale, divide odd rows by r.
for idx,target in [(6,(6*c+12*d**3-1)/3),(7,-2*(d**2+t)),
                   (9,-(4*c*d+d**4+6*d**2*t+d+3*t**2)),
                   (10,-(36*c-126*d**3+162*d*t-1)/27)]:
    assert eqs[idx].subs({0:0,1:0,4:0,5:0,9:0})==r*target


def base(pole):
    v0=[jet(p).subs({5:0}) for p in eqs]
    tpl=(0,4,10) if pole else (0,1,10)
    def coef(i,j):
        return v0[i].derivative(j)+(v0[i].derivative(1)*3/8 if pole and j==0 else 0)
    mat=[sum((coef(i,j)*ring.gen(j) for j in tpl)) for i in (4,6,7,9,10)]
    return mat+[v0[i]*ring.gen(j) for i in (5,8) for j in tpl],tpl

def xl(pole):
    deg=7
    names=('t','c','s','d','u','v','r')
    R=fmpq_mpoly_ctx.get(names,ordering='degrevlex')
    L,tpl=base(pole)
    order=(6,8,9,2)+tpl
    def cv(p):
        out=R.from_dict({tuple(m[i] for i in order):val for m,val in p.to_dict().items()})
        assert p==out.compose(*(ring.gen(i) for i in order))
        return out
    b0={};q=[]; cnt=0
    def push(p):
        nonlocal cnt
        cnt+=1
        heappush(q,(p.total_degree(),len(p),cnt,p))
    for p0 in L:push(cv(p0))
    def insert(p):
        while p:
            m=tuple(p.monomial(0))
            if m in b0:p-=p.leading_coefficient()*b0[m]
            else:
                p=p/p.leading_coefficient()
                b0[m]=p
                if sum(m)<deg:
                    for z in R.gens()[:4]:
                        push(z*p)
                break
    while q:insert(heappop(q)[3])
    print("QQ module pivots for alpha pole =",pole,":",len(b0))
    for i in sorted(b0,key=lambda m:(sum(m),tuple(-j for j in m[::-1]))):
        if sum(i)>4:continue
        p=b0[i]
        for m,k in list(p.terms()):
            if m!=i and m in b0:p-=b0[m]*k
        b0[i]=p
    T,C,S,D,U,V,Yr=R.gens()
    if not pole:
        goals=[U-5*V/2,D*Yr,S*Yr,T*Yr,D**3*V,S**3*V,T**2*V]
    else:
        goals=[U,Yr,D*V,S*V,T*V,(C-2*R.constant(1)/27)*V]
    for goal in goals:
        assert b0[tuple(goal.monomial(0))]==goal
    return len(b0)


if __name__=='__main__':
    assert xl(False)==610 and xl(True)==629
    for i,v in [(6,(2*c-O/3)*r),(10,(1-36*c)*r/27)]:
        assert jet(eqs[i]).subs({4:0,2:0,9:0,6:0})==v
    print('Integral alpha gives the 2/5 direction. Polar alpha requires c=2/27.')
