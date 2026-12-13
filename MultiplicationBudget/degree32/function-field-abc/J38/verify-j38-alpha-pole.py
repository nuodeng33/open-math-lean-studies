"""J38. Finite-D alpha poles of the original ordered B map.
Default: full symbolic chart and both minors. --cross: fixed synthesis code,
odd-residue critical elimination, A and C parity filters. No numerical roots.
"""
import sys
if not __debug__:raise RuntimeError("assertions required")

def add(*u):
    return [sum(v[i] for v in u if i<len(v)) for i in range(max(map(len,u)))]
def sc(a,v):return [a*x for x in v]
def mul(u,v):
    z=[0]*(len(u)+len(v)-1)
    for i,x in enumerate(u):
        for j,y in enumerate(v):z[i+j]+=x*y
    return z
def raw(t,extra=False):
    z,k,l,m,C,D,E,H,a,b,v,F,G,I,N,O,L0=t[:17]
    P=t[17:29]
    R=t[29:]
    A=a+2*k;B=b+2*l;h=z*P[11]
    chi=A*l+B*k-2*k*l+h
    V=[H,E,D,chi,C,B,A,0,1]
    W=[m,l,k,0,1]
    U=[0,B-l,A-k,0,1]
    L3=k*G+l*F+z*((C-A*A)*P[11]+B*P[10]+A*P[9]-P[7])
    L=[L0,O,N,L3,I,G,F];T=add(mul(V,W),L)
    G4=add(V,sc(-1,mul(U,W)),[0,0,0,-h])
    g=add(sc(z*z,add(mul(U,L),sc(-h,[0,0,0]+V))),
          sc(-z,mul(U,G4)),mul(U,U),
          sc(-z,mul(add(sc(z,V),sc(-1,U)),[0,G+z*(P[9]-A*P[11]),F+z*P[10]])),
          sc(-v,add(L,[0,0,0,-P[11]])),sc(z**3,P))
    def pi(i):return g[i]-g[8]*V[i]
    eq=[pi(6),pi(5),pi(3)-l*pi(6)-k*pi(5)]
    Y=add(mul(T,add(mul(T,V),P)),sc(R[4],V),[R[0],R[1],R[2],0,R[3]])
    if extra:return V,W,U,L,T,G4,g,eq,Y
    return eq+Y[:31]

def jac(f,s,p=101):
    y=f(s);a=[]
    for i in range(len(s)):
        c=s[:];c[i]+=p
        a.append([((k-j)//p)%p for j,k in zip(y,f(c))])
    return [list(r) for r in zip(*a)]
def det(a,p=101):
    a=[r[:] for r in a];d=1
    for j in range(len(a)):
        k=next((k for k in range(j,len(a)) if a[k][j]%p),None)
        if k is None:return 0
        if j!=k:d=-d;a[k],a[j]=a[j],a[k]
        d=d*a[j][j]%p
        for i in range(j+1,len(a)):
            l=a[i][j]*pow(a[j][j],-1,p)%p
            a[i]=[(x-l*y)%p for x,y in zip(a[i],a[j])]
    return d
def point(v):
    t=[0,-2,1,-7,9,8,9,4, v*2,v*3,v,2,3,-7,-8,-3,5, 2,1,7,3,1,2,3,4,7,12,-5,(-12*v if v else 5), -9,-8,2,3,2]
    assert len(t)==34 and raw(t)[:3]==[0,0,0]
    return t

def lam(a,p=101):
    m=[(-1)**i*det([r[1:] for j,r in enumerate(a) if j!=i])%p for i in range(len(a))]
    assert all(sum(u*r[i] for u,r in zip(m,a))%p==0 for i in range(1,len(a)))
    return m[3:]
def hankel(l):
    return det([l[i:i+11] for i in range(11)])

def ker(l,j=0,p=101):
    idx=[1,2,3,4,5,6]+([8] if j else [])
    rows=[[l[i+r] for i in idx] for r in (0,1,2,4)]
    if j:rows.append([l[3]*l[i+j]-l[j]*l[i+3] for i in idx])
    piv=[]
    for k in range(len(idx)):
        r=len(piv);z=next((i for i in range(r,len(rows)) if rows[i][k]%p),None)
        if z is None:continue
        rows[r],rows[z]=rows[z],rows[r]
        w=pow(rows[r][k],-1,p)
        rows[r]=[(x*w)%p for x in rows[r]]
        for i,a in enumerate(rows):
            if i!=r:rows[i]=[(x-a[k]*y)%p for x,y in zip(a,rows[r])]
        piv.append(k)
    if len(piv)!=len(rows):return 0
    u,v=[[(1 if k==f else -rows[piv.index(k)][f] if k in piv else 0) for k in range(len(idx))] for f in range(len(idx)) if f not in piv]
    def q(x,y):return sum(s*t*l[i+k] for i,s in zip(idx,x) for k,t in zip(idx,y))
    return (q(u,v)**2-q(u,u)*q(v,v))%p
def checks(t):
    a=jac(raw,t);l=lam(a);Y=raw(t)[3:]
    M,N,p=Y[30],Y[29],Y[27]
    tail=(24*l[8]+6*M*l[6]+6*N*l[5]-4*M*N*l[3]+38*p*l[3]*pow(7,-1,101))%101
    return [det(a),hankel(l),l[3],(8*p-7*M*N)%101,tail]+[ker(l,j) for j in (0,5,6)]

def symbolic():
    from flint import fmpz_mpoly_ctx
    ring=fmpz_mpoly_ctx.get(['x'+str(j) for j in range(34)])
    t=list(ring.gens())
    z,k,l,m,C,D,E,H,a,b,v,F,G,I,N,O,L0=t[:17]
    P=t[17:29]
    V,W,U,L,T,G4,g,eq,Y=raw(t,True)
    assert all(not r for r in G4[5:]) and not T[11] and T[12]==1
    assert not Y[31] and Y[32]==1 and not any(g[i] for i in [11,10,9,7])
    assert 24*z*P[11]==8*Y[27]-7*Y[30]*Y[29]+15*a*b
    assert [q.subs({0:0}) for q in eq]==[a-v*F,b-v*G,2*a*b+v*P[11]]
    assert all(q.derivative(17+i)==z**3*c for q,row in zip(eq,[[1,0,0],[0,1,0],[-l,-k,1]]) for i,c in zip([6,5,3],row))
    # First transformation: rescale the old octic and the second twelfth.
    # C8 = Cn/z^3, other = On/z^4, hence g is the projected residual
    # z^7(TV+P-C8*other), modulo V, after cancelling z^4.
    Cn=add(sc(z**3,V),sc(-z**2,U),[v])
    en=[0,G+z*(P[9]-V[6]*P[11]),F+z*P[10]]
    On=add(sc(z**4,T),Cn,sc(-z**3,G4),sc(2*z*z,U),sc(-v*z,W),sc(z**3,en))
    diff=add(sc(z**7,add(mul(T,V),P)),sc(-1,mul(Cn,On)),sc(-z**4,g))
    assert not any(diff[9:])
    assert all(diff[i]==diff[8]*V[i] for i in [3,5,6])
    print('Symbolic ordered-gate chart, seven projected rows, high identity and low determinant verified.')

def fast():
    symbolic()
    assert det(jac(raw,point(0)))==56
    t=point(6);a=jac(raw,t);l=lam(a)
    assert checks(t)==[58,18,29,93,61,89,63,50]
    assert all(pow(d,50,101)==100 for d in [89,63,50])
    V,W,U,L,T,G4,g,eq,Y=raw(t,True)
    assert all(sum(l[i+j]*r for j,r in enumerate(T))%101==0 for i in range(11))
    print('Vertical/horizontal full minors 56,58; Hankel 18, normal[3]=29; tail 93,61; nonsquares 89,63,50.')

def cross():
    import hashlib
    from pathlib import Path
    import sympy as sy
    import b_beta_critical as oc
    import b_beta_directions as bd
    import b_beta_orientation as bo
    from c_wall_duals import candidate
    from c_norm_filter import conormal_test
    for n,ref in [('b_beta_critical','d96a648da0ac2cea25381237bd9baff3511e63f40fa8dd49ecef014dec1e88df'),
                  ('b_beta_directions','3588902cd04c5d9c56d272cf6647ec663ddbc046f014a5cc44157636b80335ce'),
                  ('b_beta_orientation','f61f8eae308818f362002d05dbe1590b5a8d513993294dafcde48828fcfdc842'),
                  ('c_norm_filter','8bb6cfb547eef63fdbdb66b069c844796ff97eb584ba955293269990524b7343'),
                  ('ac_flag_signs','1917587b34fd15861d68c954c4a059b2992bc122df5cabc681fe125e75add667')]:
        assert hashlib.sha256(Path(sys.modules[n].__file__).read_bytes()).hexdigest()==ref
    bd.top();bd.last();bo.check_raw();bo.constant_axis()
    t=point(6);m=lam(jac(raw,t));V0,W0,U0,L0,T0,G40,g0,eq0,Y=raw(t,True)
    assert Y[30:26:-1]==[20,62,113,680]
    y=[r%101 for r in Y]
    assert bd.limit(5,m)==(63,100) and bd.limit(6,m)==(50,100)
    assert conormal_test(m,y)==(89,[4,74,21,2,42],16)
    assert [candidate(m,j) for j in (1,2,4)]==[(80,1),(87,70),(94,2)]
    poly=bo.sextic(list(map(bo.Q,Y)))
    assert poly.all_coeffs()==[-3968,-34560,209952,-127152,-576180,0,2460375]
    bo.test_prime(poly,19)
    print('A sextic irreducible mod 19; C conormal tests (80,1),(87,70),(94,2); B escape filters matched.')
    a,b,i,f,g=oc.C.gens()
    polys,h,T,V,P,R,L,matdet=oc.critical_system(y,m)
    den=22*(a+9);num=88*a+9
    assert matdet==60 and polys[0]==den*b-num and den.gcd(num)==1
    def bcut(pp):return oc.eliminate(pp,b,num,den)
    hb=bcut(polys[1]);assert all(sum(row[2:])<=1 for row in hb.monoms())
    assert bcut(h)==96*(a+51)*(a+93)
    assert hb.derivative(3).gcd(hb.derivative(4))==a+9
    def red(pp,slot=4):return oc.eliminate(bcut(pp),oc.C.gen(slot),-hb.subs({slot:0}),hb.derivative(slot))
    for slot in (3,4):
        co=hb.derivative(slot)
        tr=[red(pp,slot) for pp in polys[2:6]]
        res=[tr[0].resultant(pp,2) for pp in tr[1:]]
        rs=[res[0].resultant(pp,7-slot) for pp in res[1:]]
        assert [q.degrees()[0] for q in rs]==[560,568]
        d=rs[0].gcd(rs[1])
        special=a**2+(72 if slot==3 else 38)*a+(25 if slot==3 else 12)
        assert co==(74 if slot==3 else 59)*(a+9)*special
        assert d==(a+51)**4*(a+93)**8*special**48*(a+9)**192*(1 if slot==3 else a+26)
    for aa in [50,8,75]:
        assert hb.derivative(4).subs({0:aa})
        ii,ff=sy.symbols("i f")
        def convert(pp):
            hh=red(pp).subs({0:aa})
            assert all(not (mm[0]+mm[1]+mm[4]) for mm in hh.monoms())
            return sum(int(c)*ii**mm[2]*ff**mm[3] for mm,c in hh.to_dict().items())
        gg=sy.groebner([convert(pp) for pp in polys[2:8]],ii,ff,modulus=101)
        assert list(gg)=={75:[1],50:[ii+4*ff+5,ff**2+34*ff+9],
                           8:[ii+17*ff**2-23*ff+26,ff**3+44*ff**2+3*ff+31]}[aa]
    assert (f-35)*(f-32)==f**2+34*f+9 and (f-57)*(f*f+3)==f**3+44*f*f+3*f+31
    assert pow(-3,50,101)==100
    print('Critical elimination: two resultants of degrees 560,568 per chart; three bivariate bases and odd-degree cuts verified.')
    for aa,ff,ii in [(50,35,57),(50,32,69),(8,57,87)]:
        dct={0:aa,2:ii,3:ff}
        def val(pp):
            if type(pp) is int:return pp%101
            r=pp.subs(dct);assert all(sum(mm)==0 for mm in r.monoms())
            return int(r.leading_coefficient())
        dct[1]=val(num)*pow(val(den),-1,101)%101
        dct[4]=-val(hb.subs({4:0}))*pow(val(hb.derivative(4)),-1,101)%101
        assert not any(val(pp) for pp in polys) and not val(h)
        if aa==50:
            assert (val(P[11]),val(R[11]),val(P[10]))==((0,15,100) if ff==35 else (0,11,53))
            continue
        assert (dct[1],dct[4],val(P[11]),val(R[11]))==(20,38,29,40)
        c=T0[0];assert c==-23 and (val(R[11])-c*val(P[11]))%101==0
        assert [val(q) for q in T]==[0]+[q%101 for q in T0[1:]]
        assert [val(q) for q in V]==[q%101 for q in V0]
        assert [val(q) for q in L][:7]==[(L0[0]-c)%101]+[q%101 for q in L0[1:]]
        assert val(L[6])==2 and (dct[1]-2*t[2]-t[10]*val(L[5]))%101==0
        assert (aa-2*t[1]-t[10]*val(L[6]))%101==0
        for j in range(12):
            vj=V[j] if j<len(V) else 0
            assert (val(P[j]-2*c*vj)-t[17+j])%101==0
            rj=t[29+{0:0,1:1,2:2,4:3}[j]] if j in (0,1,2,4) else 0
            assert (val(R[j]-c*P[j]+(c*c-t[33])*vj)-rj)%101==0
    print('Both spurious projective-constant candidates excluded. Last shape returns the very same regular alpha chart with v=6, c=-23.')
if __name__=='__main__':
    fast()
    if '--cross' in sys.argv:cross()
