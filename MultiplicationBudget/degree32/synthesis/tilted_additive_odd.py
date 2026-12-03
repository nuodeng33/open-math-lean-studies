"""Solve the odd leading equations with a squarefree marked sextic at the escaping physical scale."""
from math import comb
from flint import nmod_mpoly_ctx



def solve():
    R=nmod_mpoly_ctx.get(("p","q","l","m","g","d","a","b","t","s","r"),2)
    p,q,l,m,g,d,a,b,t,s,r=R.gens()
    zero,one=R.constant(0),R.constant(1)
    def divide(f,g):
        f=f[:];n=len(g)-1;quot=[zero]*(len(f)-n)
        for i in reversed(range(len(quot))):
            quot[i]=f[n+i]
            for j in range(n):f[i+j]-=quot[i]*g[j]
        return quot,f[:n]
    def add(f,h):return [(f[j] if j<len(f) else zero)+(h[j] if j<len(h) else zero) for j in range(max(len(f),len(h)))]
    def product(f,h):
        out=[zero]*(len(f)+len(h)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(h):out[i+j]+=x*y
        return out
    target=[zero]*16+[one]
    odd_target=[q*r**(14-j) if comb(14,j)%2 else zero for j in range(15)]
    O=[g,m,l,zero,p];Co=[d,zero,q]
    def linear(D,C):
        P,K=divide(target,D)
        Dp,S=divide(P,C)
        assert not S[3]
        Po,Ko=divide(add(odd_target,product(P,O)),D)
        Op,So=divide(add(Po,product(Co,Dp)),C)
        alpha=Dp[4]-D[4]
        return add(Ko,[K[4]*g for g in Co])[1:]+add(add(Op,O),[alpha*g for g in Co])[1:]+So[1:]
    def sub(pol,vals):
        xx=list(R.gens())
        for i,v in vals.items():xx[i]=v
        return pol.compose(*xx)

    D=[t,zero,a*a,b,a,zero,one]
    C=[d,zero,s,zero,one]
    P,_=divide(target,D)
    assert divide(P,C)[1][3]==b*(a*a+s*s+d)
    rows=linear(D,[a*a+s*s,zero,s,zero,one])
    assert rows[4]==b*(q*(a*a*r*r+b*b+r**6)+m*b)
    assert rows[2]+a*rows[4]==b*q*r*r*(a*a*r*r+b*b+r**6)
    assert rows[6]==p*s+q*r*r+d
    assert rows[0]==b*(q*t*(a*a+r**4)+m*a*a*b+g*b*b)
    assert rows[11]==q*b*(s+r*r)+m*s+d*b
    assert rows[9]==q*b*(a*a+r**4)+m*s*s+d*b*s
    # q=0 removes m,g,d,p in three more linear rows; l is free.
    vanish={1:zero,3:zero,4:zero,5:p*s}
    assert sub(rows[11],vanish)==p*b*s
    assert sub(rows[10],vanish)==p*(a*a*s+b*b)
    # s=0, q=1 yields a=r^2, m=b, then r=0.
    assert sub(rows[10],{1:one,3:b,4:zero,5:zero,6:zero,9:zero,10:zero})==p*b*b
    assert all(not sub(row,{0:zero,1:one,3:b,4:zero,5:zero,6:zero,9:zero,10:zero}) for row in rows)
    # s!=0, r=0 forces s=a, p=0, m=b and g=a^2; hence t=0.
    branch={0:zero,1:one,3:b,5:zero,9:a,10:zero}
    assert sub(rows[10],branch)==a*(a*a+g)
    assert sub(rows[0],{**branch,4:a*a})==b*t*a*a
    # s,r both nonzero force b=r(a+r^2), m=0, p=1, g=t/r^2.
    branch={0:one,1:one,3:zero,5:s+r*r,7:r*(a+r*r)}
    def replace_g(row):
        f=sub(row,branch)
        return f.subs({4:0})*r*r+f.derivative(4)*t
    constraint=a*a+s*s+s*r*r+r**4
    assert replace_g(rows[9])==r**3*(a+r*r)*constraint
    T=nmod_mpoly_ctx.get(("s","a","r","t"),2)
    def project(f):
        return T.from_dict({(k[9],k[6],k[10],k[8]):c for k,c in f.to_dict().items()})
    assert project(replace_g(rows[10]))%project(constraint)==project(s*t)

    # Now b denotes the coefficient of Y when the Y^3 slot is zero.
    D=[t,b,a*a,zero,a,zero,one]
    P,_=divide(target,D)
    assert divide(P,C)[1][3]==s*b
    rows=linear(D,[zero,zero,zero,zero,one])
    assert rows[4]==b*q*(a+r*r)**2 and rows[6]==q*r*r+d
    assert rows[0]==b*(q*(a**4+a**3*r*r+a*r**6+r**8)+m*b)
    q0={1:zero,3:zero,5:zero}
    assert sub(rows[1],q0)==l*b*b and sub(rows[3],q0)==p*b*b
    q1={1:one,3:zero,5:r*r,6:r*r}
    assert sub(rows[1],q1)==l*b*b and sub(rows[3],q1)==(p+1)*b*b
    assert all(not sub(row,{**q1,0:one,2:zero}) for row in rows)
    print("All squarefree sextic heads: pure translation or exactly the cubic/linear sparse pairs.")


if __name__=="__main__":
    solve()
