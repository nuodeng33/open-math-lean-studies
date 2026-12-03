"""Recover an elevenfold angular source from the even part of its marked divisor."""
from math import gcd
from even_axis_angular import angular


def inverse(D,p,rows=(0,1,2,3)):
    half=pow(2,-1,p)
    def at(f,j):return f[j] if 0<=j<len(f) else 0
    def add(*fs):return [sum(at(f,i) for f in fs)%p for i in range(max(map(len,fs)))]
    def sc(k,f):return [k*a%p for a in f]
    def mul(f,g):return [sum(v*at(g,j-i) for i,v in enumerate(f))%p for j in range(len(f)+len(g)-1)]
    def div(f,g):
        assert g[-1]%p==1
        f=list(f);m=len(g)-1;a=[0]*max(0,len(f)-m)
        for i in reversed(range(len(a))):
            a[i]=f[m+i]%p
            for j in range(m):f[i+j]=(f[i+j]-a[i]*g[j])%p
        return a,f[:m]
    assert len(D)==7 and 2*D[5]%p==p-1 and D[6]==1
    Y=[0]*16+[1]
    P,L=div(Y,D)
    beta,n=L[4],-L[5]%p
    def odd_first(e,u2,u1,u0):
        b=(1+e*half*half)%p
        chi=(5*b-e)*half%p
        O=[u0,u1,u2,-b*half%p,(e-b)*half%p]
        po,lo=div(add([0]*14+[e],sc(-1,mul(P,O))),D)
        return [lo[5],lo[4],lo[3],(lo[2]-beta*b)%p,(lo[1]-beta*chi)%p],O,po,b,chi
    zeros=[0]*4
    base=odd_first(*zeros)[0]
    jac=[]
    for j in range(4):
        v=zeros.copy();v[j]=1
        jac.append([(a-b)%p for a,b in zip(odd_first(*v)[0],base)])
    table=[[col[j] for col in jac]+[-base[j]%p] for j in rows]
    det=1
    for j in range(4):
        inds=[i for i in range(j,4) if gcd(table[i][j],p)==1]
        if not inds:return None
        i=inds[0]
        if i!=j:
            table[j],table[i]=table[i],table[j];det=-det
        f=table[j][j]%p;det=det*f%p
        table[j]=sc(pow(f,-1,p),table[j])
        for i in range(4):
            if i!=j:table[i]=add(table[i],sc(-table[i][j],table[j]))
    e,uo2,uo1,uo0=[r[4] for r in table]
    ff,O,Po,b,chi=odd_first(e,uo2,uo1,uo0)

    def second(S,t,d):
        G=(2*(D[4]-D[3])+(5*S)*half-11*half**3)%p
        C=[t,G,S,1,1];Co=[d,chi,b]
        Dp,re=div(P,C)
        Op,ro=div(add(Po,sc(-1,mul(Co,Dp))),C)
        alpha=(Dp[4]-D[4])%p
        return C,Co,Dp,Op,re,ro,[(Op[i]-O[i]-alpha*at(Co,i))%p for i in (2,1)]
    def one_slot(S):
        r=second(S,0,0)[-1][0]
        assert (second(S,0,1)[-1][0]-r)%p==p-1
        return r
    d0=one_slot(0);d1=one_slot(1)
    r0=second(0,0,d0)[-1][1]
    r1=second(1,0,d1)[-1][1]
    assert (r1-r0)%p==10%p
    S=-r0*pow(10,-1,p)%p
    dc=(d0+S*(d1-d0))%p
    y0=second(S,0,dc);y1=second(S,1,dc)
    slope=(y1[4][3]-y0[4][3])%p
    if not slope:return (det,0)
    t=-y0[4][3]*pow(slope,-1,p)%p
    C,Co,Dp,Op,re,ro,delta=second(S,t,dc)
    assert not any(delta) and re[3]==0
    assert (Dp[3]-D[3]-Dp[4]+D[4])%p==0
    w=(D[4]-Dp[4])*half%p
    vals=[(L[3]-L[4])%p,ff[next(i for i in range(5) if i not in rows)],ro[3],ro[2],ro[1]]
    return det,slope,vals,(C,Co,Dp,Op,O,e,w,n)


def reduce_four(coords,modulus):
    a,b,c,v=coords
    p=modulus
    half=pow(2,-1,p)
    def first_even(t):
        D=[t,v,c,b,a,-half%p,1]
        remainder=[0]*16+[1]
        for i in reversed(range(11)):
            h=remainder[i+6]
            for j in range(6):
                remainder[i+j]=(remainder[i+j]-h*D[j])%p
        return (remainder[3]-remainder[4])%p
    f0=first_even(0)
    ft=(first_even(1)-f0)%p
    assert first_even(2)==(f0+2*ft)%p
    t=-f0*pow(ft,-1,p)%p
    D=[t,v,c,b,a,-half%p,1]
    minor,ct,equations,values=inverse(D,p)
    assert equations[0]==0
    return equations[1:],(ft,minor,ct),D,values


def main():
    samples=[((5,6,18,24,9),(22,8,16)),((25,13,28,26,18),(1,23,24))]
    p=29
    for x,guards in samples:
        C,D,Dp,E=angular(x,p,lambda a:pow(int(a),-1,p),divisors=True)
        coords=D[::2][1:5][::-1]
        res,piv,ev,values=reduce_four(coords,p)
        assert ev==D[::2] and tuple(a%p for a in piv)==guards
        c,co,dd,oo,o,e,w,n=values
        assert not any(res)
        assert c==C[::2] and co==C[1::2][:3]
        assert dd==Dp[::2] and oo==Dp[1::2][:5] and o==D[1::2][:5]
        assert e==E and w==x[3]
        mod=p*p
        f=reduce_four(coords,mod)[0]
        jac=[[] for _ in f]
        for j in range(4):
            arg=list(coords);arg[j]+=p
            g=reduce_four(arg,mod)[0]
            for row,a,b in zip(jac,g,f):
                assert not (a-b)%p
                row.append((a-b)//p%p)
        from itertools import permutations
        det=0
        for perm in permutations(range(4)):
            t=(-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))
            for i,j in enumerate(perm):
                t*=jac[i][j]
            det+=t
        assert det%p == (27 if x[0]==5 else 9)
        print("Four divisor coordinates",coords,"three unit guards",guards,"Jacobian determinant",det%p)


if __name__=="__main__":
    main()
