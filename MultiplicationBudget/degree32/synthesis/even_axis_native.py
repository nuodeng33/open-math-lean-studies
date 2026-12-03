"""Sparse native equations for the marked sextic, and its first-order odd part.
The generator works over a finite prime field; no symbolic division by a gate parameter.
"""
from flint import nmod_mpoly_ctx, fmpq_mpoly_ctx, fmpq


def build(prime=65521):
    names=("v","c","b","a","t","e","l2","l1","l0","s","k","z")
    ctx=fmpq_mpoly_ctx.get(names) if prime is None else nmod_mpoly_ctx.get(names,prime)
    v,c,b,a,t,e,l2,l1,l0,s,k,z=ctx.gens()
    one,zero=ctx.constant(1),ctx.constant(0)
    two=fmpq(1,2) if prime is None else pow(2,-1,prime)
    def at(p,j):return p[j] if 0<=j<len(p) else zero
    def add(*ps):return [sum((at(p,j) for p in ps),zero) for j in range(max(map(len,ps)))]
    def scale(a,p):return [a*h for h in p]
    def mul(f,g):return [sum((v*at(g,j-i) for i,v in enumerate(f)),zero) for j in range(len(f)+len(g)-1)]
    def div(f,g):
        assert g[-1]==1
        f=f[:];m=len(g)-1;q=[zero]*(len(f)-m)
        for i in reversed(range(len(q))):
            q[i]=f[m+i]
            for j in range(m):f[i+j]-=q[i]*g[j]
        return q,f[:m]
    D=[t,v,c,b,a,-two*one,one]
    P,rd=div([zero]*16+[one],D)
    bb=one+e*two**2
    chi=(5*bb-e)*two
    O=[l0,l1,l2,-two*bb,(e-bb)*two]
    Po,ro=div(add([zero]*14+[e],scale(-1,mul(P,O))),D)
    beta=rd[4]
    G=2*(a-b)+(5*two)*s-11*two**3*one
    C=[k,G,s,one,one]
    Co=[z,chi,bb]
    Dp,re=div(P,C)
    alpha=Dp[4]-a
    N=add(Po,scale(-1,mul(C,O)),scale(-1,mul(Co,add(Dp,scale(alpha,C)))))
    assert N[8:]==[zero]*(len(N)-8) and N[7]==0
    assert N[6].derivative(11)==-one
    # Three low odd constraints and the even cubic slot are all affine in k.
    final=[re[3],*(N[j]-C[j]*N[4] for j in (3,2,1))]
    assert all(not f.derivative(10).derivative(10) for f in final)
    pol=[rd[3]-rd[4],ro[5],ro[4],ro[3],ro[2]-beta*bb,ro[1]-beta*chi,N[6],N[5],*final]
    return ctx,pol


def main():
    ctx,pol=build(None)
    v,c,b,a,t,e,l2,l1,l0,s,k,z=ctx.gens()
    assert pol[6].derivative(11)==-ctx.constant(1) and not pol[6].derivative(7)
    assert pol[7].derivative(7)==-ctx.constant(2)
    assert pol[10].derivative(8)==2*a+s-fmpq(3,4)
    # Simultaneous small support and two true odd directions. The two high
    # equations can remove z and l1 with universal constant pivots.
    names=[str(t) for t in ctx.gens()]
    even={"v":5,"c":4,"b":3,"a":2,"t":6,"s":2,"k":4}
    odd={"e":0,"l2":2,"l1":3,"l0":4,"z":2}
    for f,d,isodd in zip(pol,(13,9,10,11,12,13,2,3,7,5,6,7),
                          (False,True,True,True,True,True,True,True,False,True,True,True)):
        for mon in f.to_dict():
            assert sum(mon[i]*{**even,**odd}[v] for i,v in enumerate(names))<=d
            assert sum(mon[i] for i,v in enumerate(names) if v in odd)<=int(isodd)
    print("Twelve native equations of degrees", [p.total_degree() for p in pol])
    print("Quartic constant column affine; two universal signed pivots -1 and -2.")


if __name__=="__main__":
    main()
