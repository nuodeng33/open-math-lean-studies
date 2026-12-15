"""Exact checks for COMPACT-AUDIT. Requires SymPy, python-flint. No writes."""
from sympy import S, symbols, expand, Poly
from flint import nmod_mat

if not __debug__:
    raise RuntimeError("Enable assertions")

a,b,q,j,x,y,z,Q,M,N,O,U,V,W,T = symbols("a b q j x y z Q M N O U V W T")
d,f=x-a,y-b
g=z-a*f-b*d
A=x-2*a
B=y-2*b
C=z-2*a*y-2*b*x+6*a*b
mu=M-a*d
H6=N-b*f-d*mu
H5=O-a*g-f*mu
H3=T-g*mu-a*H5-b*H6
u=U-q*H6-j*A
w=V-q*H5-j*B
r=W-q*H3-j*C
D=r-(y-3*b)*u-(x-3*a)*w
flag=(2*u*w,u*(2*w*A+D),w*(2*u*B+D),2*u*w*C+r*D)

t,lam,eta,e,s,H=symbols("t lam eta e s H")
n1,n2,n4=symbols("n1 n2 n4")
ma=list(symbols("m0:15"))+[S.Zero,S.One]
ma[7],ma[9],ma[10],ma[11],ma[12],ma[13],ma[14]=T,O,N,z,M,y,x
deg=[3,*range(5,31)]
base=ma[:15]+[Q,j,U,V,n4,W,n2,n1]
p=101

def jet(v):
    v=expand(v)
    assert v.is_polynomial(t)
    return v.coeff(t,0)+t*v.coeff(t,1)

def squares(u):
    return [sum(u[i]*u[k-i] for i in range(max(0,k+1-len(u)),min(k+1,len(u)))) for k in deg]

def check(label,sub,para,dr,guard=None,roots=None):
    """At t=0, take the full Jacobian including the normal column."""
    na=[S.Zero,n1,n2,W,n4,V,U,jet((q*g).xreplace(sub)),j,
        jet((q*f).xreplace(sub)),jet((q*d).xreplace(sub)),S.Zero,jet(q.xreplace(sub))]
    vs=base+[para,lam,eta,t]+([H] if guard is not None else [])
    dd=dict(zip((8,6,5,3),dr))
    yy=[a-b+(lam*na[k] if k<=12 else 0)+eta*dd.get(k,0)
        for k,a,b in zip(deg,squares(ma),squares(na))]
    if guard is not None: yy.append(guard)
    cp={v:(i+2)**2-5*i for i,v in enumerate(vs)}
    cp[t]=0
    cp[Q]=-3
    def mod(y):
        z=S(y.xreplace(cp))
        return int(z.p)*pow(int(z.q),-1,p)%p
    mat=[[f.diff(v) for v in vs] for f in yy]
    for root in roots or [None]:
        if root is not None:
            cp[H]=root
            assert mod(guard)==0 and mod(guard.diff(H))
        mm=nmod_mat([[mod(a) for a in row] for row in mat],p)
        expected={'L':{None:29},'K0':{None:11},'K1':{None:55},
                  'P1':{37:98,64:30},'P2':{20:52,22:74}}
        assert int(mm.det())==expected[label][root]
        print(label,root,'det',int(mm.det()),'rank',mm.rank(),flush=True)

def ordinary():
    sub={q:t*Q,b:1/t}
    dc=[jet(t**4*a.xreplace(sub)) for a in flag]
    assert [a.subs(t,0) for a in dc]==[0,0,0,-2*Q**2]
    check('L',sub,a,dc)
    sub={q:t*Q,a:1/t}
    dc=[expand(t**4*a.xreplace(sub)) for a in flag]
    dc0=[jet(c) for c in dc]
    assert all(expand(c.subs(t,0)-z0)==0 for c,z0 in
               zip(dc0,[0,2*Q**2*b,0,2*Q**2*b*(y-4*b)]))
    check('K0',sub,b,dc0)
    delta=Q*(x*y-z)+j*y-V
    sub[b]=t*delta/(2*Q)+t*t*e
    dc1=[jet(c.subs(b,sub[b])/t**2) for c in dc]
    c8,c6,c5,c3=[a.subs(t,0) for a in dc1]
    assert expand(c8-Q*delta)==expand(c5-y*c8)==expand(c3-y*c6-delta*(j*y-V))==0
    assert c6.diff(e)==2*Q**2
    check('K1',sub,e,dc1)

def center(k):
    """Resolve the two scales on which the last coordinate can cancel."""
    sub={q:Q*t**(k+1)/H,a:1/t,b:H/t**k}
    zz=[expand(t**(2*k+2)*a.xreplace(sub)) for a in flag]
    c8,c6,c5=[jet(a/t) for a in zz[:3]]
    c3=jet(zz[3])
    cp0=c3.subs(t,0)
    assert expand(cp0-(12*j**2*H**2-8*Q**2 if k==1 else
                       12*j**2*H**2-6*j*Q*H**3-2*Q**2*H**4))==0
    assert c8.subs(t,0)==0
    if k==1:
        assert expand(c6.subs(t,0)-2*(Q**2/H-j*Q-2*j**2*H))==0
        assert expand(c5.subs(t,0)-2*(3*Q**2+5*j*Q*H-2*j**2*H**2))==0
    else:
        assert c6.subs(t,0)==0
        assert expand(c5.subs(t,0)-4*j*H**2*(Q*H-j))==0
    cp={Q:-3,j:(16+2)**2-5*16}
    roots=[r for r in range(1,p) if int(cp0.xreplace(cp).subs(H,r))%p==0]
    assert len(roots)==2
    for r in roots:
        assert int(c5.xreplace(cp).subs(t,0).subs(H,r))%p
    check('P'+str(k),sub,s,[c8,c6,c5,s*c5],c3-s*t*c5,roots)

def supports():
    """Check all monomials, including negative exponents at the outer ends."""
    for i,fi in enumerate(flag):
        terms=Poly(expand(a**2*b**2*fi.subs(q,Q/(a*b))),a,b,domain='EX').terms()
        hull=[]
        for (r0,s0),coeff in terms:
            h,k=r0-2,s0-2
            assert h<=4 and h+k<=4 and h+2*k<=6 and k<=4
            if h+k==4 or h+2*k==6:
                hull.append((h,k,coeff))
        assert hull==([] if i!=3 else [(4,0,-8*Q**2),(2,2,12*j**2),
                                        (0,3,-6*j*Q),(-2,4,-2*Q**2)])
    print('All four Laurent supports verified',flush=True)

supports()
ordinary()
center(1)
center(2)
