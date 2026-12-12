"""Mixed Y5,Y6 factors of the C signed norm. q=X^2 coefficient, V=X/X^2."""
from flint import fmpq_mpoly_ctx

ctx=fmpq_mpoly_ctx.get(('A','B','D','U','V','c','T','Y','J','p4')+tuple('p'+str(i) for i in range(6,33)))
one=ctx.constant(1)
zero=ctx.constant(0)
A,B,D,U,V,c,T,Y,J,p4,*pp=ctx.gens()
chi=(5*A*B-A*Y-B*T)/2+J
C=[one,zero,A,B,D,chi,U,V*U,c]
y=[one,zero,T,Y,p4,3*J+T*Y/2,*pp]



def series(k,n):
    a=y.copy()
    for _ in range(k):
        for i in range(1,n+1):
            a[i]-=sum((C[j]*a[i-j] for j in range(1,min(i,8)+1)),zero)
    w=[one]
    for i in range(1,n+1):
        w.append((a[i]-sum((w[j]*w[i-j] for j in range(1,i)),zero))/2)
    return w

w=series(3,9)
assert not w[5]
t6,t5,t3=w[6],w[7],w[9]+A*w[7]+B*w[6]
R11=2*series(1,13)[13]
rem=y.copy()
for i in range(25):
    for j in range(1,9):
        rem[i+j]-=C[j]*rem[i]
i7,i6,i5,i3=[rem[32-j] for j in (7,6,5,3)]



def coef(pp,j,i):
    return ctx.from_dict({(*mm[:j],0,*mm[j+1:]):k for mm,k in pp.to_dict().items() if mm[j]==i})

qs=[i7,i5*t6-i6*t5,i3*t6-i6*t3,R11,t6,t5,t3]

def check():
    for pp,bounds in zip(qs,[(4,2,1),(5,4,2,1),(5,4,3,1),(2,)]):
        assert pp.degrees()[5]==len(bounds)-1
        assert tuple(coef(pp,5,i).degrees()[3] for i in range(len(bounds)))==bounds
    def lead(j,k,d):
        return coef(coef(qs[j],5,k),3,d)
    assert lead(0,0,4)==4*V
    assert lead(2,2,3)==-18*V
    assert lead(0,2,1)==3*((4*A-T)*V+4*B-Y)
    assert lead(1,3,1)==3*((4*A-T)*V-4*B+Y)/2
    assert lead(3,0,2)==3*V/2
    print("C mixed: full bidegree bounds and five leading coefficients verified.")


if __name__=="__main__":
    check()
