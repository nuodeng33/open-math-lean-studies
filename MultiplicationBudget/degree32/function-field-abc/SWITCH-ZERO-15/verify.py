"""Finite-field certificates for SWITCH-ZERO-15. Run Python without -O."""
from charts import (ma,nn,low,ell,x,y,z,b,h,r,j,Q,t,w,V,chart,symbol,
                    prep,line,values,interp,curve_det,nmod_mat,nmod_poly)

if not __debug__:
    raise RuntimeError("Enable assertions")
p,wp=101,13
assert (3*wp**2-2)%p==(wp**2+3*wp-6)%p==0

def column(A):
    ns,n=A.nullspace()
    assert n==1
    return [row[0] for row in ns.tolist()]

def hank(v):
    vv=dict(zip(low,v))
    return nmod_mat([[vv.get(i+k,0) for i in ell]for k in ell],p)

def cone(Z,pt):
    a0,b0,c0,d0=(int(Z[ell.index(i)]) for i in (8,6,5,3))
    xx,yy,zz=[pt[v] for v in (x,y,z)]
    return a0*(2*d0+yy*b0+xx*c0-(2*zz-xx*yy)*a0)-3*b0*c0

def test_pencil(mu,nu,pt,dmax,B=None):
    Gm,Gn=hank(mu),hank(nu)
    assert Gm.det()
    rhs=B if B is not None else [1]*8
    ge,fe=[],[]
    for a0 in range(15):
        G=Gm*a0+Gn
        Z=[]
        for i in range(8):
            gg=[row[:i]+[val]+row[i+1:] for row,val in zip(G.tolist(),rhs)]
            Z.append(nmod_mat(gg,p).det())
        ge.append(cone(Z,pt))
        fe.append(sum(val*zz for val,zz in zip(B,Z)) if B is not None else G.det())
    f,g=interp(fe,p),interp(ge,p)
    assert f.degree()==dmax and f.gcd(g).degree()==0
    print("  det,deg f,deg g,deg gcd:",int(Gm.det()),f.degree(),g.degree(),f.gcd(g).degree())

def factor_test(name,seeds,ff,ww,var,D):
    # The determinant has already been cleared column by column.
    count={"P1":4,"P2":1}.get(name,0)
    cand=set(range(D-count+1))
    for seed in seeds:
        cu=line(ww,seed)
        F=curve_det(ff,cu,D,p)
        assert F.degree()==D
        assert F(D+1)==nmod_mat(ff(*values(cu,D+1,p)),p).det()
        if count:
            a0,a1,d=cu[var.index(Q)]
            assert d==1 and a1%p
            F,rest=divmod(F,nmod_poly([a0,a1],p)**count)
            assert not rest
        ds=sorted(z0.degree() for z0,e in F.factor()[1] for _ in range(e))
        s={0}
        for d in ds:
            s|={n+d for n in s}
        cand&=s
        print("  seed, factors:",seed,ds)
    assert cand=={0,D-count}

def critical(name,seeds,a0,dmax):
    print(name)
    mat,var,ww,D,shifts=symbol(name)
    ys,vs,fixed,weights,c=chart(name)
    assert sum(shifts)==(6 if name=="P1" else 0)
    # Verify every nonzero monomial has the claimed row minus column weight.
    from sympy import Poly, cancel
    for i,row in zip(low,mat):
        for u,shift,entry in zip(vs,shifts,row):
            if entry==0:
                continue
            expected=(32 if u in ma else 2*c)-i-weights[u]+shift
            for powers in Poly(cancel(entry),*var).monoms():
                assert sum(a*b0 for a,b0 in zip(ww,powers))==expected
    ff=prep(mat,var,wp,p)
    factor_test(name,seeds,ff,ww,var,D)
    cu=line(ww,0)
    F=curve_det(ff,cu,D,p)
    assert F(a0)==0 and F.derivative()(a0)!=0
    vv=values(cu,a0,p)
    pt=dict(zip(var,vv))
    pt[fixed]=1
    assert pt[Q] and (name!="K0" or pt[b])
    if name=="K1":
        assert pt[h] and ((pt[x]*pt[y]-pt[z])+pt[j]*pt[y]-pt[V])%p
    if name[0]=="P":
        assert pt[h]
    aa=nmod_mat(ff(*vv),p)
    mu=column(aa.transpose())
    kk=column(aa)
    assert kk[-1] # tangential part has full rank 19
    # Gradient up to a common nonzero scalar by the rank-one adjugate.
    dgv=[v for v in vs[:-1] if v!=fixed]
    dm=[[expr.diff(v) for v in dgv] for row in mat for expr in row]
    df=prep(dm,var,wp,p)
    dc=nmod_mat([[l*m for l in mu for m in kk]],p)*nmod_mat(df(*vv),p)
    d=dict(zip(dgv,dc.tolist()[0]))
    # Recover the coordinate fixed at 1 by the N scaling on det = 0.
    d[fixed]=-sum(pt[u]*d[u]*(2 if u in [h,r] else 1) for u in dgv if u in [Q,j,h,r]+nn)
    rhs=[d[u]*pow(pt[Q],s,p) for s,u in zip(shifts,vs[:-1])]
    col=next(i for i,val in enumerate(mu) if val)
    A=nmod_mat([row[:-1]+[int(i==col)] for i,row in enumerate(aa.tolist())],p)
    nu=[row[0] for row in A.transpose().solve(nmod_mat([[v] for v in rhs+[0]],p)).tolist()]
    assert any(d.values())
    B=[int(d[ma[i]]) for i in ell] # twice nu(M X^i)
    test_pencil(mu,nu,pt,dmax,B)

def exceptional(name):
    print("exception",name)
    ys,vs,fixed,weights,c=chart(name)
    sl={"K0":{b:0},"K1":{V:Q*(x*y-z)+j*y},"P2":{h:0}}[name]
    y0=[f.subs(t,0).subs(sl) for f in ys]
    vs0=[v for v in vs if v!=t and v not in sl]
    J=[[f.diff(v).subs({fixed:1,Q:1}) for v in vs0] for f in y0]
    var=ma[:15]+[v for v in vs0 if v not in ma and v!=fixed]
    vv=values(line([weights[u] for u in var],1),0,p)
    pt=dict(zip(var,vv))
    pt[fixed]=pt[Q]=1
    assert pt.get(h,1)
    mat=nmod_mat(prep(J,var,0,p)(*vv),p)
    ns,d=mat.transpose().nullspace()
    assert d==2
    mu,nu=ns.transpose().tolist()[:2]
    test_pencil(mu,nu,pt,8)

critical("L",[5,6],31,7)
critical("K0",[7,11],35,7)
critical("K1",[1,3],88,7)
critical("P1",[1],11,6)
critical("P2",[2,3],38,5)
for label in ["K0","K1","P2"]:
    exceptional(label)
