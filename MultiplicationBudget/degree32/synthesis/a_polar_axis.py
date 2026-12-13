"""Finite quartic with a dominant off-diagonal coefficient as K grows."""
from a_real_finite_flag import sp,cv,sy,V,oriented,x,y,h,G,d,P,Q


def scaleaxis(n):
    wt={0:4,3-n:2,3:1,4:2,35:2,39-n:1}
    wt.update({i:4 for i in range(22,35)})
    rows=[]
    for j in range(6):
        vv=oriented(j).subs({n:1})
        def deg(mm):return sum(m*wt.get(i,0) for i,m in enumerate(mm))
        u0={}
        for mm,c in vv.to_dict().items():
            dd=deg(mm)
            if dd<=8:u0.setdefault(dd,{})[mm]=c
        rows.append({e:cv(V.from_dict(terms)) for e,terms in u0.items()})
    return rows


def zero_axes():
    T,b,E=sy[36],sy[5],sy[0]
    for n in (1,2):
        c=Q if n==1 else P
        op=P if n==1 else Q
        m=y if n==1 else x
        rr=scaleaxis(n)
        sets=[(0,2),(n,2),(3-n,4),(3,3),(5,5),(4,5)]
        assert all(min(rr[i])==e for i,e in sets)
        args={m:T*(h*h+d/4)/2,G:h*h+d/2}
        assert all(sp.expand(rr[i][2].subs(args))==0 for i in (0,n))
        args[c]=sp.factor(sp.solve(rr[3][3].subs(args),c)[0])
        assert sp.cancel(args[c]-2*T*h*(3*d+8*h*h)/(3*(d+4*h*h)))==0
        args[E]=sp.factor(sp.solve(rr[3-n][4].subs(args),E)[0])
        assert sp.cancel(rr[5][5].subs(args)-(-1)**n*T*h*(3*d+8*h*h)*(d*d+30*d*h*h+32*h**4)/(6*(d+4*h*h)))==0
        pt={m:T/8,G:sp.Rational(1,2),d:1,E:0,h:0,c:0}
        mat=sp.Matrix([rr[i][e] for i,e in sets]).jacobian([m,G,E,c,h]).subs(pt)
        last=sp.Matrix([v[e+1].subs(pt) if e+1 in v else 0 for v,e in ((rr[i],e) for i,e in sets)])
        j0=mat[:5,:].det()
        assert sp.expand(j0+3*T*(b if n==1 else 1)/2)==0
        assert sp.expand(mat.row_join(last).det()-j0*3*T*op/64)==0
        # The off-axis parameter zero leaves an exact impossible solution E=0.
        for i in range(6):
            f=cv(oriented(i).subs({n:1,0:0,37:0,38:0,3:0,
                                  **{j:0 for j in range(22,35)}}))
            assert sp.expand(sp.sympify(f).subs({m:T*d/8,G:d/2}))==0
    print("Both vanishing axes: first transverse coefficient 3T/64, exact zero section.")


def exceptional():
    from a_shift_high import ee,ctx
    from a_shift_zero import symbols,names,sp
    shape=[]
    for ii,pp in enumerate(ee):
        dd=[3,5,5,5,8,8,8][ii]
        nn=[0,2,2,2,3,3,3][ii]
        part={}
        for mm,cc in pp.to_dict().items():
            a0,b0=mm[0]+2*mm[1]+mm[2]+mm[3]+3*mm[4],mm[1]-mm[2]+mm[4]
            assert a0<=dd and b0<=nn
            if a0==dd:part[(nn-b0,0,*mm[2:])]=cc
        shape.append(symbols(ctx.from_dict(part)))
    c,r,ll,h,bb,aa=names[0],names[2],names[3],names[4],names[5],names[6]
    init={bb:names[20]/3}
    E=[z.subs(init) for z in shape]
    for i,v in ((3,c),(0,r),(1,h),(4,ll)):
        init[v]=sp.solve(E[i].subs(init),v)[0]
    Y5,Y6=[sp.factor(E[j].subs(init)) for j in (5,6)]

    d=sp.Symbol('d')
    S13=names[20]
    rev={aa:sp.solve(init[c]-d,aa)[0]}
    M5=sp.cancel(Y5.subs(rev))
    M6=sp.cancel(Y6.subs(rev))
    assert sp.diff(M5,names[16])==-2 and sp.diff(M5,d,2)==-37*S13/48 and M5.diff(d).subs({d:0})==0
    assert sp.diff(M6,names[14])==-2 and not M5.has(names[14])
    assert sp.rem(sp.cancel((M6-M6.subs({d:-d}))/2-sp.Rational(19,24)*S13*d**3),M5,d)==0
    det=sp.Matrix(shape[:6]).jacobian([c,r,ll,h,bb,aa]).subs(init)
    assert sp.cancel(det.det().subs(rev)+37*S13**3*d/4)==0
    assert init[r].subs(rev).cancel()==S13*d/32
    assert ee[6].derivative(22)==2*ctx.gen(1)*ctx.gen(0)**3
    print("Critical u-axis: quadratic, 19/24 odd part and Jacobian checked.")
    return M5,M6


if __name__=="__main__":
    zero_axes()
    exceptional()
