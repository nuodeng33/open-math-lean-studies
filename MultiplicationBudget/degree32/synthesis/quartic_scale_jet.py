"""Characteristic-zero mixed Taylor obstruction at the quartic leading scale.

All eliminants except the last pairwise univariate resultants are computed
over Q. The final projection uses an independently checked degree bound
and a degree-preserving reduction modulo 17.
"""
from fractions import Fraction
from math import comb
from flint import fmpq_mpoly_ctx, fmpq_poly, nmod_mpoly_ctx
from d1_nzero_jets import Rational


def determinant(mat):
    a=[row[:] for row in mat]; prev=1;sgn=1
    for i in range(len(a)-1):
        j=next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None:return 0*a[0][0]
        if j!=i:a[j],a[i]=a[i],a[j];sgn=-sgn
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                a[j][k]=(a[i][i]*a[j][k]-a[j][i]*a[i][k])/prev
        prev=a[i][i]
    return sgn*a[-1][-1]


def coeff(ctx,f,axis,j):
    return ctx.from_dict({e[:axis]+(0,)+e[axis+1:]:v for e,v in f.to_dict().items() if e[axis]==j})


def div_monic_z(ctx,f,d):
    q=ctx.constant(0);z=ctx.gens()[0];deg=int(d.degrees()[0])
    while f and f.degrees()[0]>=deg:
        m=int(f.degrees()[0]);term=coeff(ctx,f,0,m)*z**(m-deg)
        q+=term;f-=term*d
    return q,f


def base_model():
    ctx=fmpq_mpoly_ctx.get(("z","c","p","r","d"))
    z,c,p,r,d=ctx.gens()
    C=z*z+z+c;D=z**3+p*z*z+r*z+d
    q,rem=div_monic_z(ctx,z**8,D)
    Z=q-C*D
    alpha=coeff(ctx,Z,0,4)
    U,V=div_monic_z(ctx,Z-alpha*C*C,C)
    beta=coeff(ctx,rem,0,2)
    bc=D**2+D*(2*alpha*C+U)+beta
    bd=q+C*D
    columns=[z*bc,bc,z*z*bd,z*bd,bd,D*C,D,ctx.constant(1)]
    mat=[[coeff(ctx,h,0,j) for h in columns] for j in range(8)]
    # The translation jet always gives the derivative of z^8.
    jet=[2,1,3,2*p,r,U.derivative(0),V.derivative(0),
         (rem-beta*C).derivative(0)]
    assert sum((c*v for c,v in zip(columns,jet)),ctx.constant(0))==8*z**7
    return ctx,mat,(C,D,alpha,U,bc,bd)


def projected(p_zero=False, mu_pivot=False):
    ctx,mat,base=base_model()
    z,c,p,r,d=ctx.gens()
    if p_zero: mat=[[f.subs({2:0}) for f in row] for row in mat]
    det=determinant(mat)
    assert det.degrees()[1]==1
    if not p_zero: assert len(det)==53
    # At p!=0 change to r/p²,d/p³; at p=0 keep the two unscaled variables.
    new=list(ctx.gens())
    if p_zero:new[2]=ctx.constant(0)
    else:new[3]=r*p**2;new[4]=d*p**3
    def change(f):return f.compose(*new)
    Rational.ring=ctx
    den=det.derivative(1);num=-det.subs({1:0})
    tval=Rational(change(num),change(den))
    def sub(f):
        if not f:return Rational(0)
        return sum((Rational(change(coeff(ctx,f,1,j)))*tval**j
                    for j in range(int(f.degrees()[1])+1)),Rational(0))
    matskip=[row for i,row in enumerate(mat) if i!=2]
    cofactors=[(-1)**j*determinant([row[:j]+row[j+1:] for row in matskip]) for j in range(8)]
    pivot=sub((15*cofactors[0]-6*cofactors[1])/4) if mu_pivot else sub(cofactors[0])
    K=[sub(f)/pivot for f in cofactors]
    if mu_pivot and not p_zero:
        g0=6*r**4-2*r**3*d-16*r**3+9*r*r*d+24*r*r-26*r*d-12*r+10*d*d+7*d+2
        g2=9*r**4-24*r*r*d+6*r*r+12*r*d*d-8*r*d-4*r+12*d*d+1
        assert K[0].p*(12*p*g0)==-g2*K[0].q
    C,D,al,U,Bc,Bd=map(sub,base)
    cdir=K[0]*z+K[1]; ddir=K[2]*z*z+K[3]*z+K[4]
    H=C*ddir**2+2*cdir*D*ddir+al*(D*cdir**2+2*C*cdir*ddir)
    H+=D*cdir*K[5]+ddir*(cdir*U+C*K[5]+K[6])
    mu=K[0]*ctx.constant(15)/4-K[1]*3/2
    Q=Rational(new[2]+ctx.constant(1)/2)
    diff=Q*Q-ctx.constant(3)/4
    lam=-diff/(30*K[0]**2*diff+2*mu**2)
    mixed=(Bc+Bd*z)/3-z**6+lam*(K[0]**2*(5*Bc-Bd*z)/2+2*H)
    mixed-=Rational(coeff(ctx,mixed.p,0,5),mixed.q)*Bd/2
    assert mixed.p.degrees()[0]==3
    polys=[Rational(coeff(ctx,mixed.p,0,j),mixed.q).p for j in range(4)]
    guards=[change(den),pivot.p,lam.q,mixed.q]
    if not p_zero:
        guards.append(p)
    for j,f in enumerate(polys):
        for h in guards:
            while True:
                g=f.gcd(h)
                if g.is_constant():break
                f=f/g
        polys[j]=f
    return ctx,polys,guards


def verify_p_zero():
    ctx,rows,_=projected(True)
    for var,target in ((4,ctx.gens()[3]),(3,ctx.gens()[4])):
        g=rows[0].resultant(rows[1],var)
        for j in (2,3):
            g=g.gcd(rows[0].resultant(rows[j],var))
        assert g/g.leading_coefficient()==target**20
    print("p=0 chart: eliminating a coordinate forces r=d=0, outside the two pivots.")


def base_points(forms):
    x=fmpq_poly([0,1])
    mod=(3*x**3-6*x**2+9*x-4)*(12*x**6-48*x**5+95*x**4-104*x**3+78*x**2-36*x+7)
    assert mod.degree()==9 and mod.gcd(mod.derivative()).degree()==0
    # Solve the two eliminated guards simultaneously in this algebra.
    A=12*(x+1)*(-2*x**3+9*x**2-26*x+7)-10*(-24*x*x-8*x)
    B=12*(x+1)*(6*x**4-16*x**3+24*x*x-12*x+2)-10*(9*x**4+6*x*x-4*x+1)
    assert A.gcd(mod).degree()==0
    y=(-B*A.xgcd(mod)[1])%mod
    assert not (6*x**4-2*x**3*y-16*x**3+9*x*x*y+24*x*x-26*x*y-12*x+10*y*y+7*y+2)%mod
    assert not (9*x**4-24*x*x*y+6*x*x+12*x*y*y-8*x*y-4*x+12*y*y+1)%mod
    def powers(z,n):
        vals=[fmpq_poly([1])]
        for _ in range(n):vals.append(vals[-1]*z%mod)
        return vals
    xp=powers(x,max(int(f.degrees()[3]) for f in forms))
    yp=powers(y,max(int(f.degrees()[4]) for f in forms))
    for f in forms:
        terms=[(int(k[3]),int(k[4]),v) for k,v in f.to_dict().items()]
        for j in range(12):
            for a in range(j+1):
                b=j-a
                val=sum((xp[i-a]*yp[l-b]*(v*comb(i,a)*comb(l,b))
                         for i,l,v in terms if i>=a and l>=b),fmpq_poly([]))
                assert not val%mod
    return mod


def degree_bound(f,g):
    # The upper Newton slopes of f over Q(r), at r=infinity.
    def heights(h):
        H={}
        for k in h.to_dict():
            i,j=int(k[3]),int(k[4])
            H[j]=max(H.get(j,-1),i)
        return H
    f0,g0=heights(f),heights(g)
    hull=[]
    for j,i in sorted(f0.items()):
        while len(hull)>=2:
            b,c=hull[-2:]
            if (i-c[1])*(c[0]-b[0])<(c[1]-b[1])*(j-c[0]):break
            hull.pop()
        hull.append((j,i))
    assert hull[0][0]==0
    bound=hull[-1][1]*max(g0)
    for (x,y),(xx,yy) in zip(hull,hull[1:]):
        v=Fraction(yy-y,xx-x)
        bound+=(xx-x)*max(Fraction(i)-v*j for j,i in g0.items())
    return bound


def verify_open():
    _,rows,guards=projected(False)
    forms=[]
    for f in rows[1:]:
        res=rows[0].resultant(f,2)
        factors=res.factor()[1]
        surviving=[g for g,_ in factors if not any(not h%g for h in guards)]
        assert len(surviving)==1
        forms.append(surviving[0])
    assert all(forms[i].gcd(forms[j]).is_constant() for i in range(3) for j in range(i))
    h=base_points(forms)
    # Confirm the nine centres really occur on the two excluded guards,
    # as well as carrying their order-twelve Taylor vanishing.
    ctx=rows[0].context()
    _,_,_,r,d=ctx.gens()
    g0=6*r**4-2*r**3*d-16*r**3+9*r*r*d+24*r*r-26*r*d-12*r+10*d*d+7*d+2
    g2=9*r**4-24*r*r*d+6*r*r+12*r*d*d-8*r*d-4*r+12*d*d+1
    assert all(any(not G%f for G in guards) for f in (g0,g2))
    field=nmod_mpoly_ctx.get(("r","d"),17)
    def red(f):
        return field.from_dict({tuple(map(int,k[3:])):
              int(v.numerator)*pow(int(v.denominator),-1,17)%17 for k,v in f.to_dict().items()})
    reduced=list(map(red,forms))
    assert all(f.degrees()[4]==g.degrees()[1] for f,g in zip(forms,reduced))
    pairs=((0,1),(0,2),(1,2))
    R=[reduced[i].resultant(reduced[j],1) for i,j in pairs]
    bounds=[degree_bound(forms[i],forms[j]) for i,j in pairs]
    assert bounds==[2880,2720,2671]
    assert R[1].degrees()[0]==2720 and R[2].degrees()[0]==2671
    x=field.gens()[0]
    H=sum((x**j*(int(v.numerator)*pow(int(v.denominator),-1,17)%17)
           for j,v in enumerate(h.coeffs())),field.constant(0))
    quotient=R[0].gcd(R[1]).gcd(R[2])/H**144
    assert [(int(f.degrees()[0]),int(e)) for f,e in quotient.factor()[1]]==[(2,1)]*3
    print("Regular rank-seven chart: nine order-twelve centres, 144 forced multiplicities.")
    print("Degree bounds 2880,2720,2671. The residual gcd modulo 17 has degrees 2,2,2.")


def verify_zero_first_component():
    ctx,polys,guards=projected(False,True)
    _,_,p,r,d=ctx.gens()
    L=6*r**4-2*r**3*d-16*r**3+9*r*r*d+24*r*r-26*r*d-12*r+10*d*d+7*d+2
    G=9*r**4-24*r*r*d+6*r*r+12*r*d*d-8*r*d-4*r+12*d*d+1
    assert any(not f%L for f in guards)
    # The same rational mixed equations are obtained by changing the
    # kernel generator wherever both normalizations exist.
    _,original,_=projected(False)
    assert all(a*b.leading_coefficient()==b*a.leading_coefficient() for a,b in zip(polys,original))

    def reduce_d(f):
        while f.degrees()[4]>=2:
            j=int(f.degrees()[4])
            f=12*(r+1)*f-coeff(ctx,f,4,j)*d**(j-2)*G
            while f and not f%(r+1):f/=r+1
        return f
    reduced=[]
    for f in polys:
        a,b=[coeff(ctx,f,2,j) for j in (0,1)]
        assert not a%G and not b%G
        reduced.append(reduce_d((f-a-b*p)/p**2))
    eliminants=[reduce_d(reduced[0].resultant(f,2)).resultant(G,4) for f in reduced[1:]]
    gcd=eliminants[0].gcd(eliminants[1]).gcd(eliminants[2])
    quad=3*r*r+6*r-7
    cub=3*r**3-6*r*r+9*r-4
    six=12*r**6-48*r**5+95*r**4-104*r**3+78*r*r-36*r+7
    expected=(r+1)**21*quad**4*cub**10*six**10
    assert gcd*expected.leading_coefficient()==expected*gcd.leading_coefficient()
    assert all(len(f.factor()[1])==1 and f.factor()[1][0][1]==1 for f in (quad,cub,six))

    x=fmpq_poly([0,1]);phi=3*x**3-6*x*x+9*x-4
    d1=-x*x/2+2*x-fmpq_poly([5])/6
    d2=(24*x*x+8*x)*(12*(x+1)).xgcd(phi)[1]-d1
    for mod,value,excluded in [(phi,d1,True),(phi,d2,False),(x+1,fmpq_poly([5])/4,False)]:
        def eval_at(f):
            ans=[fmpq_poly([]) for _ in range(int(f.degrees()[2])+1)]
            for e,c in f.to_dict().items():
                j=int(e[2])
                ans[j]=(ans[j]+c*(x**int(e[3])%mod)*(value**int(e[4])%mod))%mod
            while ans and not ans[-1]:ans.pop()
            return ans
        def rem(f,g):
            f=f[:]
            while f and len(f)>=len(g):
                k=len(f)-len(g);co=f[-1]*g[-1].xgcd(mod)[1]%mod
                for j,v in enumerate(g):f[k+j]=(f[k+j]-co*v)%mod
                while f and not f[-1]:f.pop()
            return f
        assert not eval_at(G)
        if excluded:
            assert not eval_at(L)
            continue
        gg=eval_at(polys[0])
        for f in polys[1:]:
            q=eval_at(f)
            while q:gg,q=q,rem(gg,q)
        assert len(gg)==3 and not any(gg[:2])
    # Confirm p=0 with the alternative pivot also yields only r=d=0.
    ctx,rows,_=projected(True,True)
    for axis,coord in ((4,r),(3,d)):
        f=rows[0].resultant(rows[1],axis)
        for q in rows[2:]:f=f.gcd(rows[0].resultant(q,axis))
        assert f/f.leading_coefficient()==coord**20
    print("Kernel leading coefficient zero: degree 2/6 or a p^2-only fibre.")


if __name__=='__main__':
    verify_p_zero()
    verify_open()
    verify_zero_first_component()
