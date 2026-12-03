"""The unramified fifteen-degree point on the loose octic-constant line."""
from flint import fmpz_mpoly_ctx, nmod_mpoly_ctx, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from even_axis_binary_neighbours import native_system
from even_axis_weight_64 import Laurent
def native():
    _,_,r,_=native_system(1)
    Z=r[0].context();J,C,B,A,T,E,L,H,S,K=Z.gens()
    sub=[2*J,C,B,A,T,E,L,2*H,S,2*K]
    ff=[]
    for z in r:
        z=z.compose(*sub);deg=z.degrees()[6];p=Z.constant(0)
        for m,val in z.to_dict().items():
            mm=list(m);i=mm[6];mm[6]=0;mm[2]+=deg-i
            p+=Z.from_dict({tuple(mm):val})*(A*A+2*B*L)**i
        ord2=min((abs(int(co))&-abs(int(co))).bit_length()-1 for co in p.to_dict().values())
        ff.append(p//(2**ord2))
    return Z,ff

def initial_unit_chart(alternate=False):
    Z,ff=native()
    F=nmod_mpoly_ctx.get(Z.names(),2)
    j,c,b,a,t,e,l,h,s,k=F.gens()
    q=e+1
    residual=[F.from_dict({m:int(co)%2 for m,co in f.to_dict().items()}) for f in ff]
    assert residual[0]==c*(j*c+c*a*(b+1)+b*t)
    assert residual[3]==c*c*a*a+t*(b*a*q+b*h+a**3)
    assert residual[5]==c*(c*(b*a*q+b*h+a**3)+a*a*t)
    xs=list(Z.gens());xs[4]*=xs[1]
    F2=[f.compose(*xs) for f in ff]
    W=Laurent(('a','b','z','q'),64);a,b,z,q,ia,ib,iz,iq=W.ring.gens();zero=W.ring.constant(0)
    cv=z*z;hv=(a*q+a**3*ib+z*a*a*ib);jv=a*(b+1)+b*z
    x=[jv,cv,b,a,z,q-1,zero,hv,zero,zero]
    W0=lambda i:W.bit(W.eval(F2[i],x),0)
    x[8]=W.bit(W.red(W0(2)*ib*iz**3),0);x[9]=W.bit(W.red(W0(1)*ib),0);x[6]=W.bit(W.red(W0(7)*ib**2),0)
    piv=[(5,7),(3,1),(4,0),(2,8),(1,9),(7,6)]
    invs=[ib*iz**4,ia**2*iz**2,ib*iz**3*iq,ib*iz**3,ib,ib**2]
    if alternate:
        piv[2]=(0,0)
        invs[2]=iz**4
    assert all(not W0(i) for i in range(10))
    for l,((i,j),v0) in enumerate(zip(piv,invs)):
     assert W.bit(W.red(W.eval(F2[i].derivative(j),x)*v0),0)==W.ring.constant(1)
     assert all(not W.bit(W.eval(F2[i].derivative(k),x),0) for _,k in piv[l+1:])
    for m in range(1,3):
     for (i,j),inv in zip(piv,invs):
      h=W.bit(W.eval(F2[i],x),m);x[j]+=2**m*W.bit(W.red(inv*h),0)
     assert all(not W.bit(W.eval(F2[i],x),m) for i,j in piv)
    r=[W.eval(F2[i],x) for i in ((4,6,8,9) if alternate else (0,6,8,9))]
    if alternate:
        assert all(not any(m[7] for m in p.to_dict()) for p in r+x)
    return W,x,r

def toplain(p):
 R=nmod_mpoly_ctx.get(('a','b','z','q'),2)
 d=[tuple(int(m[j]-m[j+4]) for j in range(4)) for m,co in p.to_dict().items() if int(co)%2]
 if not d:return R.constant(0)
 lo=tuple(map(min,zip(*d)))
 return R.from_dict({tuple(x-y for x,y in zip(m,lo)):1 for m in d})
def constraints(W,x,r):
    a,b,z,q,*_=W.ring.gens()
    init=[toplain(W.bit(f,1)) for f in r]
    A,B,Z0,Q=init[0].context().gens()
    quotient_guard=A*A*(A*A+A*Z0+Z0*Z0)**2
    combined=init[2]+Z0**4*init[0]
    assert not combined % quotient_guard
    assert all(int(v)%4==0 for v in W.red(r[3]-r[2]).to_dict().values())
    assert all(int(v)%4==0 for v in W.red(r[1]-b*q*r[0]).to_dict().values())
    rows=[init[0],combined//quotient_guard,
      toplain(W.bit(W.red(r[3]-r[2]),2)),
      toplain(W.bit(W.red(r[1]-b*q*r[0]),2))]
    def units(f):
     for xx in (A,B,Z0,Q):
      while f and not f%xx:f//=xx
     return f
    subs=[A,A*B,A*Z0,Q]
    F=[units(p.compose(*subs)) for p in rows]
    return F,units

def finite_field(F,units):
    A,B,Z0,Q=F[0].context().gens()
    assert F[0]+F[1]==Q*Z0**5*(B+1)**2*(A+B**2*Q+1)
    one_case=[units(f.subs({1:1})) for f in F[1:]]
    p1=A*(Z0**3+Z0**2+1)+Z0**3*Q
    assert one_case[0]==p1*(Z0**2+Z0+1)**2
    assert units(p1.resultant(one_case[2],3))==(Z0+1)**6
    sub=[1+Q*B*B,B,Z0,Q]
    m1,m2,m3=[units(f.compose(*sub)) for f in F[1:]]
    g=units(m1.resultant(m2,3));h=units(m2.resultant(m3,3))
    rg,rh=g,h
    while not rg%(B+1):rg=rg//(B+1)
    while not rh%(B+1):rh=rh//(B+1)
    eliminant=units(rg.resultant(rh,1))
    assert sorted((p.degrees()[2],int(e)) for p,e in eliminant.factor()[1])==[(1,23),(2,2),(4,1),(8,1),(15,1)]
    nf=Z0**15+Z0**14+Z0**10+Z0**8+Z0**7+Z0**5+Z0**4+Z0**3+Z0**2+Z0+1
    odd_guard=Z0**2+Z0+1
    quartic=Z0**4+Z0+1
    octic=Z0**8+Z0**7+Z0**5+Z0+1
    assert eliminant==(Z0+1)**23*odd_guard**2*quartic*octic*nf
    K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(2)([int(nf.to_dict().get((0,0,i,0),0)) for i in range(16)]),var='z')
    P=fq_default_poly_ctx(K)
    zz=K.gen()
    def pol(f,j,b=None,q=None,a=None):
     point=[a,b,zz,q];deg=f.degrees()[j]
     if deg<0:return P.zero()
     dd=[K.zero() for _ in range(deg+1)]
     for m,co in f.to_dict().items():
      val=K(int(co))
      for i,n in enumerate(m):
       if i!=j and n:val*=point[i]**int(n)
      dd[m[j]]+=val
     return P(dd)
    bbpoly=pol(rg,1).gcd(pol(rh,1));assert bbpoly.degree()==1;bb=-bbpoly[0]/bbpoly[1]
    qp=pol(m2,3,bb);assert qp.degree()==1;qq=-qp[0]/qp[1]; aa=1+qq*bb**2
    for f in F:assert pol(f,3,bb,a=aa)(qq)==0
    def det(m):
     d=K.one()
     for j in range(len(m)):
      kk=next((i for i in range(j,len(m)) if not m[i][j].is_zero()),None)
      if kk is None:return K.zero()
      m[j],m[kk]=m[kk],m[j];d*=m[j][j];inv=K.one()/m[j][j]
      for i in range(j+1,len(m)):
       c=m[i][j]*inv;m[i]=[x-c*y for x,y in zip(m[i],m[j])]
     return d
    jac=[[pol(f.derivative(j),3,bb,a=aa)(qq) for j in range(4)] for f in F]
    assert det(jac)==sum((zz**i for i in (13,10,9,8,6,5,4,3)),K.zero())
    ar,br,zr=aa,aa*bb,aa*zz
    cc=zr*zr
    raw=(ar,br+ar+1,cc+ar*ar,qq-1,(ar+1)*qq+ar**2/br,qq*(cc+ar**2))
    assert all(not r.is_zero() for r in raw)
    return K,(ar,br,zr,qq)


def dropped_unit(W,r,F):
    # Additional branch if the original second and first sextic slots need only be integral.
    A,B,Z,Q=F[0].context().gens()
    assert F[2].subs({2:1})==A*(B+1)**2
    assert F[0].subs({1:1,2:1})==A+Q
    a,b,z,q,*_=W.ring.gens()
    def div2(f):
        assert all(int(co)%2==0 for co in f.to_dict().values())
        return W.ring.from_dict({m:int(co)//2 for m,co in f.to_dict().items()})
    g=z**5*(a*a+a*z+z*z)**2*(a**3+b*b*q+a*a)
    h=W.red(b*z**9*div2(r[2])+a**4*z*z*(a-z)**2*div2(r[0]))
    other=W.bit(W.red(h-(b-a)**2*g),1)
    # At the common residue b=z=q=a, this is a^11*(a^3+1).
    dd={}
    for m,co in other.to_dict().items():
        k=sum(int(m[j]-m[j+4]) for j in range(4))
        dd[k]=(dd.get(k,0)+int(co))%2
    assert sorted(k for k,c in dd.items() if c)==[11,14]


def vanishing_Q():
    W,x,r=initial_unit_chart(alternate=True)
    ends=[]
    for f,n in ((r[0],1),(r[1],2),(r[2],1),(W.red(r[3]-r[2]),2)):
        p=W.bit(f,n)
        assert any(m[3]==0 for m in p.to_dict())  # toplain removes no Q at this step
        assert not any(m[7] for m in p.to_dict())
        g=toplain(p)
        a,b,z,q=g.context().gens()
        g=g.subs({3:0}).compose(a,a*b,a*z,q)
        for unit in (a,b,z):
            while not g%unit:g=g//unit
        ends.append(g)
    f,g,_,h=ends
    cubic=z**3+z**2+1
    assert f==cubic*(z**2+z+1)**2
    assert h%cubic==(z+1)*(b+1)**2 and g.subs({1:1})%cubic==z+1
    print("At Q=0, T at the middle scale and C a unit, the remaining cubic angle gives incompatible rows.")


def last_corner(equations):
    # At the unique possible F2 residual corner with c_norm=Q-1=0,
    # eliminate Q between rows 1 and 2 before using the square-small y+1.
    a,y,z,q=equations[0].context().gens()
    m=equations[1].derivative(3);n=equations[2].derivative(3)
    assert equations[1].degrees()[3]==equations[2].degrees()[3]==1
    assert not (m*equations[2]-n*equations[1])%(y+1)**2
    central={0:1,1:1,2:1,3:1}
    assert m.subs(central)==1 and not n.subs(central)
    Z,rows=native()
    sub=list(Z.gens());sub[4]*=sub[1]
    rows=[p.compose(*sub) for p in rows]
    def value(poly,coordinates):
        from math import prod
        return sum(int(v)*prod(c**int(k) for c,k in zip(coordinates,mon))
                   for mon,v in poly.to_dict().items())%16
    point=[1,1,1,1,1,0,0,1,0,0]
    order=[(5,7),(3,1),(4,0),(2,8),(1,9),(7,6)]
    for step in range(4):
        for i,j in order:
            err=value(rows[i],point)
            assert err%2**step==0
            point[j]+=2**step*((err//2**step)%2)
        assert all(value(rows[i],point)%2**(step+1)==0 for i,_ in order)
    assert [value(rows[i],point) for i in (0,6,8,9)]==[0,8,8,0]
    print("The last c_norm=E_norm=0 residual point has third divided Witt coefficient 1.")


def guards(W,x,K,point):
    def ev(p):
        res=K.zero()
        for m,c in p.to_dict().items():
            val=K(int(c)%2)
            for j,n in enumerate(point):
                k=int(m[j]-m[j+4])
                val*=n**k if k>=0 else K.one()/n**(-k)
            res+=val
        return res
    a,b,z,q=point
    assert all(not n.is_zero() for n in (a*a+z*z,b+a+1,q-1,(a+1)*q+a*a/b,
                     q*(a*a+z*z),ev(x[8])+a+1,ev(x[8])))
    Z=fmpz_mpoly_ctx.get(('J','C','B','a','z'))
    j,c,b,a,z=Z.gens();one=Z.constant(1);N=[Z.constant(0)]*16+[one]
    D=[4*z*c,8*(a*a+c+2*j),4*(a*a+c),8*(b+a+1),2*a,-2*one,one]
    for i in reversed(range(11)):
        for j in range(6):N[i+j]-=N[i+6]*D[j]
    assert all(int(v)%128==0 for v in N[5].to_dict().values())
    a,b,z,*_=W.ring.gens()
    fifth=W.eval(N[5]//128,[x[0],x[1],b,a,z])
    assert all(int(v)%2==0 for v in fifth.to_dict().values())
    assert ev(W.bit(fifth,1))==sum((K.gen()**i for i in (14,12,10,6,5,3,2,0)),K.zero())


def main():
    W,x,r=initial_unit_chart()
    F,units=constraints(W,x,r)
    dropped_unit(W,r,F)
    last_corner(F)
    vanishing_Q()
    K,point=finite_field(F,units)
    guards(W,x,K,point)
    print("One simple odd local degree at the zero-mixed-weight chart, with f=15 and e=1.")
    print("The angular target and half-difference guards are nonzero, and the normalized tenth readout has v2=-14.")


if __name__=="__main__":
    main()
