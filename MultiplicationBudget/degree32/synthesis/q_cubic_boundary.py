"""Exact five-deficit calculation at an unbounded B half-difference.

Optional python-flint. All row identities are expansions over Q with eight
independent angular/head variables. No numerical root search is used.
"""
from flint import fmpq_mpoly_ctx


def bezout_gap():
    """A Nullstellensatz certificate, measuring degree in only the four angles."""
    ring=fmpq_mpoly_ctx.get(("u","v","x","y","s"))
    u,v,x,y,s=ring.gens()
    F=4*u**3-7*u-4*v+1
    G=12*u*u+36*u+16*v-5
    E=8*u**3+12*u*u*(x+y)+32*u*x*y-52*u*(x+y)+18*u-16*v*(x+y)+8*v-32*x*y+7*(x+y)-2
    equations=[4*x*y+4*x+4*y-1,10*u+4*v-1+(4*v+2)*y,
               -4*x*y+x+y+s*(4*v+2)*(x-y),F+G*x,F+G*y,E]
    basis=[[ring.constant(int(i==j)) for i in range(6)] for j in range(6)]
    def combine(*terms):
        return [sum((factor*rep[j] for factor,rep in terms),ring.constant(0))
                for j in range(6)]
    def evaluated(rep):
        return sum((a*b for a,b in zip(rep,equations)),ring.constant(0))
    extra=(10*y-4)*(4*y+4)+(10*y+21)*(1-4*y+s*(4*v+2))
    g=combine(((10*y-4)*G/4,basis[0]),((10*y+21)*G/4,basis[2]),
              (-extra/4,basis[3]),(extra/4,basis[4]))
    assert evaluated(g)==G
    f=combine((1,basis[4]),(-y,g))
    p=combine((4,f),(1,g))
    assert evaluated(p)==16*u**3+12*u*u+8*u-1
    D=12*u*u+36*u-13
    H=160*u-48
    X=60*u*u+20*u-17
    Y=-12*u*u+4*u+1
    ey=combine((-4,basis[1]),(y+1,g))
    ex=combine((D,basis[0]),(-4*x-4,ey))
    assert evaluated(ey)==D*y-Y and evaluated(ex)==H*x-X
    short=16*(12*u*u-52*u+7)-256*v
    n=combine((16*D*H,basis[5]),(16*(X*D+Y*H)-8*D*H,g),
              (-short*D-16*(32*u-32)*Y,ex),
              (-short*H-16*(32*u-32)*H*x,ey))
    cert=combine((-24972733440*u**5-8571013632*u**4+15466753536*u**3-
                  325107456*u**2-5388083392*u+2936792160,p),
                 (765096*u*u+674394*u+476635,n))
    assert evaluated(cert)==6229852160
    degrees=[max(sum(e[:4]) for e in a.to_dict()) for a in cert]
    print("Integral unit-ideal numerator 6229852160; four-angle multiplier degrees:",degrees)
    return degrees


def main():
    ring=fmpq_mpoly_ctx.get(("u","v","x","y","A","B","K","L"))
    u,v,x,y,a,b,K,L=ring.gens()
    one,zero=ring.constant(1),ring.constant(0)
    k,l=(K+a)/2,(L+b)/2
    chi=a*l+b*k-2*k*l
    d,f=a+k,b+l
    p27=2*(chi+a*l+b*k)+2*d*f+2*a*f+2*b*d+chi
    # Each dictionary is a polynomial in the scaled input variable, indexed
    # by ordinary degree. Only angular losses 0,2,3,5 enter the claimed rows.
    divisor={
        0:{12:one,8:one,4:u+one/2,0:v+3*u},
        2:{10:d,6:a,2:(a-k)/2+u*k+x*K},
        3:{9:f,5:b,1:(b-l)/2+u*l+y*L},
        5:{7:chi+a*l+b*k,3:chi},
    }
    numerator={0:{32:one},2:{30:3*a+2*k},3:{29:3*b+2*l},5:{27:p27}}
    quots,rem={},{}
    for n in (0,2,3,5):
        row=[zero]*33
        for j,c in numerator[n].items():
            row[j]+=c
        for m in (2,3,5):
            if n-m in quots:
                for j,c in divisor[m].items():
                    for i,w in enumerate(quots[n-m]):
                        row[j+i]-=w*c
        q=[zero]*21
        for i in range(20,-1,-1):
            q[i]=row[i+12]
            for j,c in divisor[0].items():
                row[j+i]-=q[i]*c
        quots[n],rem[n]=q,row[:12]
    r0=rem[0][8]
    r11,r9,r10,r7=rem[5][11],rem[3][9],rem[2][10],rem[5][7]
    r6,r5,r3=rem[2][6]-a*r0,rem[3][5]-b*r0,rem[5][3]-chi*r0
    head=10*u+4*v-1
    slope=4*v+2
    F=4*u**3-7*u-4*v+1
    G=12*u**2+36*u+16*v-5
    assert 2*r11==K*L*(4*x*y+4*x+4*y-1)
    assert 2*r9==L*(head+slope*y) and 2*r10==K*(head+slope*x)
    assert r7-a*r9-b*r10==K*L*(-4*x*y+x+y)
    assert -4*r6==K*(F+G*x) and -4*r5==L*(F+G*y)
    E=(8*u**3+12*u*u*(x+y)+32*u*x*y-52*u*(x+y)+18*u
       -16*v*(x+y)+8*v-32*x*y+7*(x+y)-2)
    assert -8*r3+4*(b*r6+a*r5)==K*L*E
    # Constant univariate certificates for the branch x!=y. P and all three
    # simultaneous denominators/obstructions below have no common root.
    from flint import fmpq_poly as Poly
    z=Poly([0,1]); P=16*z**3+12*z*z+8*z-1
    D=12*z*z+36*z-13
    X=60*z*z+20*z-17; H=160*z-48; Y=-12*z*z+4*z+1
    V=5-12*z*z-36*z
    num=((16*(8*z**3+18*z-2)+8*V)*D*H
         +(16*(12*z*z-52*z+7)-16*V)*(X*D+Y*H)
         +16*(32*z-32)*X*Y)
    for test in (D,H,num):
        assert P.gcd(test).degree()==0
    print("Seven universal leading rows and three univariate coprimality tests passed.")
    bezout_gap()


if __name__=="__main__":
    main()
