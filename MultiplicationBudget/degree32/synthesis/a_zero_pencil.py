"""The finite quartic part of the K -> 0 end of the cubic pencil."""
from a_real_finite_flag import sp,sy,V,cv,oriented,x,y,h,G,d,P,Q
from a_shift_zero import ee,face,names,symbols,layer
from a_shift_high import K,u,w,g,l,b,a,R,S,one,ctx


def vanish():
    for j,expr in [(5,-K*K*w*R[15]**2/2)]:
        assert face(ee[j],(2,2,1,2,3))==(5,expr)
    assert face(ee[5],(9,3,2,5,10))==(20,-K*K*w*R[15]**2/2-2*K*u**2*l*R[15]-4*K*w**3*l)
    print("Row 5 excludes the non-Hankel small center.")


def subaxis(n,wt):
    vv={0:wt,3-n:1,3:1,4:2}
    rr=[]
    for i in range(6):
        yy=oriented(i).subs({n:1,35:0})
        by={}
        for mm,c in yy.to_dict().items():
            e=sum(vv[j]*mm[j] for j in vv)
            if e<=5:by.setdefault(e,{})[mm]=c
        rr.append({e:sp.sympify(cv(V.from_dict(dic))) for e,dic in by.items()})
    return rr


def axes():
    r,E=sy[34],sy[0]
    for n in (1,2):
        rr=subaxis(n,3)
        m=y if n==1 else x
        c=Q if n==1 else P
        v={c:-r,m:-r/2,h:1,G:1}
        assert min(rr[3-n])==3 and min(rr[4])==min(rr[5])==4
        terms=[rr[3-n][3],rr[4][4],rr[5][4]]
        expected=([-E*sy[5]-r,-r*(E+7)/2,2*(E*r-2*E*sy[5]+2*r)] if n==1
                  else [E-r,(8*E+r)/2,-4*(E+r)])
        assert all(sp.expand(g.subs(v)-f)==0 for g,f in zip(terms,expected))
        init={h:1,G:1,m:0,c:0,r:0}
        raw=[terms[0],terms[2] if n==1 else -terms[2]]
        d0=-sy[5] if n==1 else sp.S.One
        jet=sp.Matrix(raw).jacobian([c,E]).subs(init)
        assert jet.subs({E:0})==sp.Matrix([[1,d0],[-4,4*d0]])
        assert all(not f.subs(init).subs({E:0}) for f in raw)
    print("Two axes checked with no use of the third target.")

def secondaxis(n,wt):
    vv={0:wt,3-n:2,3:1,4:2,39-n:1}
    vv.update({j:1 for j in range(22,35)})
    rr=[]
    for i in range(6):
        yy=oriented(i).subs({n:1,35:0})
        by={}
        for mm,c in yy.to_dict().items():
            e=sum(vv[j]*mm[j] for j in vv)
            if e<=5:by.setdefault(e,{})[mm]=c
        rr.append({e:sp.sympify(cv(V.from_dict(dic))) for e,dic in by.items()})
    return rr

def final_axis():
    for n in (1,2):
        rr=secondaxis(n,4)
        m=y if n==1 else x
        c=Q if n==1 else P
        r,T,E=sy[34],sy[36],sy[0]
        v={m:(T-r)/2,h:1,G:1}
        d0=-sy[5] if n==1 else sp.S.One
        for i,e,lhs in [(3,3,4*T-3*c-3*r),(3-n,4,c+d0*E),(5,5,(-1)**(n-1)*(-4*c+4*d0*E))]:
            assert min(rr[i])==e and sp.expand(rr[i][e].subs(v)-lhs)==0
        assert min(rr[4])==5
        assert sp.expand(rr[4][5].subs(v).subs({c:0,E:0,r:4*T/3})+T)==0
    print("The residual r/l term is essential; row 4 gives -T.")

def finite_ell():
    U,V=names[1],names[2]
    X=list(ctx.gens())
    X[21]=3*u+4*a
    X[20]=3*w+4*b
    X[18]=12*a*b+9*a*w+9*b*u+6*u*w
    X[34]=4*u*w
    X[4]=-one/2
    X[3]=one
    y0=[layer(i,0) for i in range(7)]
    assert not any(f.compose(*X) for f in y0)
    ind=[1,2,4,18,34]
    jac=sp.Matrix([[symbols(f.derivative(i).compose(*X)) for i in ind] for f in y0])
    def ef(i):
        vv=layer(i,1)
        return symbols(vv.compose(*X))
    er=sp.Matrix([ef(i) for i in range(7)])
    qq=er[5:,:]-jac[5:,:]*jac[:5,:].inv()*er[:5,:]

    H=sp.Symbol('H');τ=names[34]
    sub={names[6]:(names[21]-3*U)/4,names[5]:(names[20]-3*H/U)/4,V:H/U,**{names[j]:4*H*names[j]/τ for j in range(22,34)}}
    F,G=[sp.cancel(z.subs(sub)) for z in qq]

    assert sp.factor(jac[:5,:].det())==9*U*V/2
    db=sp.Matrix([symbols(pp.derivative(5).compose(*X)) for pp in y0])
    mat=jac[:5,:3].row_join(db[:5,:]).row_join(jac[:5,4])
    assert sp.factor(mat.det())==-9*U**2*V/2
    p6=sp.Poly(sp.cancel(F*U**3),U)
    assert p6.degree()==6 and p6.LC()==25*names[20]/64 and p6.nth(0)==25*H**3/16
    assert sp.cancel(F.diff(names[32])-2*H*U/τ)==0
    assert sp.cancel(G.diff(names[30])-2*H*U/τ)==0
    assert not F.has(names[30])
    print("Unit ell: two row jets, two pivots and the sextic checked.")
    return p6.as_expr(),sp.cancel(G*U**4)


def quintic():
    ps=[symbols(face(row,(1,0,1,1,1))[1].subs({0:1})) for row in ee]
    U,W,l1,h,b1,a1=names[1:7]
    p0,q0,Z,τ=names[21],names[20],names[18],names[34]
    sub={b1:(q0+τ/U)/3,h:(p0-a1)*U/2}
    f=[sp.cancel(v.subs(sub)) for v in ps]

    def solve(f,t):
        return sp.cancel(-f.subs({t:0})/f.diff(t))
    sa=solve(f[3],a1)
    sl=solve(f[5],l1)
    sw=solve(f[4],W)
    def red(eq):
        return sp.cancel(sp.cancel(sp.cancel(eq.subs({W:sw})).subs({l1:sl})).subs({a1:sa}))
    F0,F6=[red(f[i]) for i in (0,6)]
    d=5*τ+2*q0*U
    num=sp.cancel(F0*12*τ*U*d**2)
    rem=sp.cancel(F6*108*τ*d**3)
    assert sp.Poly(num,U).degree()==5 and sp.Poly(rem,U).degree()==6
    assert num.subs({U:0})==125*names[33]*τ**4
    assert sp.cancel(num.subs({U:-5*τ/(2*q0)})+
                     225*τ**3*(2*names[32]*q0-5*τ*Z+2*τ*q0*p0)**2/(4*q0**3))==0
    assert sp.cancel(F0.diff(names[30])-1)==0 and not F6.has(names[30])
    assert sp.cancel(F6.diff(names[14])+2*U**3)==0 and not F0.has(names[14])
    jac=sp.Matrix(ps[1:6]).jacobian([W,l1,h,b1,a1]).subs(sub)
    assert sp.expand(jac.det(method='berkowitz')-12*τ*U**9*d)==0
    print("Quintic, guards and signed pivot verified.")
    return num,rem


if __name__=="__main__":
    vanish()
    axes()
    final_axis()
    finite_ell()
    quintic()
