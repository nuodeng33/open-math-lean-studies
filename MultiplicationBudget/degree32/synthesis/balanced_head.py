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
    ring=fmpq_mpoly_ctx.get(("u","v","x","y","A","B","K","L","t"))
    u,v,x,y,a,b,K,L,tt=ring.gens()
    one,zero=ring.constant(1),ring.constant(0)
    k,l=(K+a)/2,(L+b)/2
    chi=a*l+b*k-2*k*l-2*x*y/3
    d,f=a+k,b+l
    p27=2*(chi+a*l+b*k)+2*d*f+2*a*f+2*b*d+chi
    # Each dictionary is a polynomial in the scaled input variable, indexed
    # by ordinary degree. Only angular losses 0,2,3,5 enter the claimed rows.
    divisor={
        0:{12:one,8:one,4:u+one/2,0:v+3*u},
        2:{10:d,6:a+x/3,2:(a-k)/2+u*k+x*(1+3*tt)/6},
        3:{9:f,5:b+y/3,1:(b-l)/2+u*l+y*(1+3*tt)/6},
        5:{7:chi+a*l+b*k,3:chi+(l*x+k*y)/3},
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
    import sympy as sp
    U,V,X,Y,T=sp.symbols('U V X Y T')
    def cv(poly):
        return sum(sp.Rational(int(c.numerator),int(c.denominator)) *
                   U**int(e[0])*V**int(e[1])*X**int(e[2])*Y**int(e[3])*T**int(e[8])
                   for e,c in poly.to_dict().items() if not(e[4] or e[5]))
    fs=[cv(f) for f in (r11,r9,r6,r5,r3-(a*r5+b*r6)/2)]
    f7=cv(r7-a*r9-b*r10)
    # The heads K,L have been factored homogeneously. Verify that this
    # loses no equation before setting them to 1 in the small systems.
    for f,dx,dy in [(r11,1,1),(r9,0,1),(r10,1,0),(r6,1,0),(r5,0,1),
                     (r7-a*r9-b*r10,1,1),(r3-(a*r5+b*r6)/2,1,1)]:
        assert all(i[2]+i[6]==dx and i[3]+i[7]==dy and not(i[4] or i[5])
                   for i in f.to_dict())
    assert sp.expand((cv(r10)-cv(r9)).subs(Y,X))==0
    equal=[f.subs({T:0,Y:X}) for f in fs+[f7]]
    normal=[f.subs(T,0) for f in fs]
    distinct=normal+[sp.cancel((normal[2]-normal[3])/(X-Y))]
    opposite=[f.subs(Y,-X) for f in fs]
    for label,rows,variables in [
        ("equal",equal,(X,V,U)),("distinct",distinct,(X,Y,V,U)),
        ("vanishing sigma head",opposite,(X,T,V,U))]:
        basis=sp.groebner(rows,*variables,order="grevlex",domain=sp.QQ)
        assert len(basis.polys)==1 and basis.polys[0].as_expr()==1
        print(label+": unit ideal over Q")
    # For distinct nearby valuations one of X,Y goes to zero and the
    # other has a pole. Ratios of the two lower rows tend to a unit or
    # go to zero as read off from their exact coefficients.
    f=sp.expand(normal[2]).coeff(X,0)
    g=sp.expand(normal[2]).coeff(X,1)
    assert sp.expand(normal[3]-(f+Y*g))==0
    for name,lett in [("T5 dominates",1),("T6 dominates",0)]:
        h=sp.expand(normal[1]).coeff(Y,lett)
        basis=sp.groebner([f,g,h],V,U,order="lex",domain=sp.QQ)
        assert len(basis.polys)==1 and basis.polys[0].as_expr()==1
        print(name+": limiting two-variable ideal is the unit ideal")
if __name__=="__main__":
    main()
