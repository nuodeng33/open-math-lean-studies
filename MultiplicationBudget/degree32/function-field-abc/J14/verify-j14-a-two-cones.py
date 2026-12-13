"""J14: exact A-axis certificate at two weighted directions. No numeric solver."""
import sys
from flint import fmpq as Q, fmpq_mpoly_ctx as CT, fmpq_mat as Mat
if not __debug__: raise RuntimeError('enable assertions')
tags=[i for i in range(31) if i not in (0,1,2,4)]
def amap():
    names='A B chi d f t6 t5 t3 a b omega alpha v8 v6 v5 v4 v3 v2 v1 v0 q j n4 n2 n1 r12 r8'.split()
    ctx=CT.get(names+['X'],ordering='lex')
    A,B,chi,d,f,t6,t5,t3,a,b,omega,alpha,v8,v6,v5,v4,v3,v2,v1,v0,q,j,n4,n2,n1,r12,r8,X=ctx.gens()
    C=X**8+A*X**6+B*X**5+chi*X**3
    T=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
    e=X**4+a*X**2+b*X
    M=(T+omega*C)*e+alpha*T+v8*X**8+v6*X**6+v5*X**5+v4*X**4+v3*X**3+v2*X**2+v1*X+v0
    N=q*T+j*C+n4*X**4+n2*X**2+n1*X
    Y=M**2-N**2+r12*T+r8*C
    hp=chi-A*(f-B)-B*(d-A)+2*(d-A)*(f-B)
    hl=chi-A*b-B*a+2*a*b
    rx=CT.get(names,ordering='lex')
    def coeff(P,i=0):
        return rx.from_dict({m[:-1]:v for m,v in P.to_dict().items() if m[-1]==i})
    assert not coeff(Y,31) and coeff(Y,32)==1
    F=[coeff(Y,i) for i in tags]
    guards=[coeff(g) for g in (hp,hl,q,b)]
    return F,guards
F,guards=amap()
J=[[g.derivative(i) for i in range(27)] for g in F]
def lin(v,T):
    D=Mat([[d(*v) for d in row] for row in J])
    f=Mat([[g(*v)-t] for g,t in zip(F,T)])
    return D,f
def floor_grid(q,N):
    return Q(q.p*N//q.q,N)
def refine(seed,T):
    v=[Q(t,10**14) for t in seed]
    for i in range(2):
        D,f=lin(v,T)
        step=D.solve(f)
        v=[floor_grid(t-step[j,0],10**36) for j,t in enumerate(v)]
    return v
def lip(f,v,r,k,w):
    # Sum of absolute values of all k-th partial derivatives on the box.
    a=[abs(x)+r*y for x,y in zip(v,w)]
    b=Q(0)
    for m,c in f.to_dict().items():
        z,d,d2=abs(c),0,0
        for x,y,ex in zip(a,w,m):
            for _ in range(ex):
                z,d,d2=z*x,x*d+y*z,x*d2+2*y*d
        b+=d if k==1 else d2
    return b
def sig(z):return int(z>0)-int(z<0)
def witness(seed,delta,axis=16):
    sg=seed[0]
    T=[sg*int(i==axis) for i in tags]
    v=refine(seed[1:],T)
    D,f=lin(v,T)
    B=D.inv()
    t=B*f
    rows=B.tolist()
    w=[max(Q(1,1000),sum(map(abs,u))) for u in rows]
    w=[Q((z*10**6).p//(z*10**6).q+1,10**6) for z in w]
    r=2*delta
    gp=[]
    for g in guards:
        val=g(*v)
        assert abs(val)>r*lip(g,v,r,1,w)
        gp.append(sig(val))
    assert gp[2]==1
    h0=[lip(g,v,r,2,w) for g in F]
    H=max(sum(abs(e)*b0 for e,b0 in zip(row,h0))/w0 for row,w0 in zip(rows,w))
    assert all(abs(t[i,0])<=delta*w[i]/100 for i in range(27))
    assert all(sum(map(abs,row))<=wi for row,wi in zip(rows,w))
    assert r*H<Q(49,100)
    qint=v[20]-r*w[20],v[20]+r*w[20]
    assert qint[0]>0
    sign=sig(D.det())
    print('Y16',sg,'radius',delta,'det sign',sign,'hp,hl,q,b',gp,
          'gain*1000 <',1+int(r*H*1000))
    return v,D,sign,qint

def parity():
    # Reflection and exchange: verify identities on all 1544 monomials.
    odd=(1,2,4,6,7,9,14,16,18,24)
    flip=(20,21,22,23,24)
    assert sum(len(g) for g in F)==1544
    assert len(odd)%2==sum(i%2 for i in tags)%2==0 and len(flip)%2==1
    for g,i in zip(F,tags):
        for m in g.monoms():
            assert (sum(m[j] for j in odd)-i)%2==0
            assert sum(m[j] for j in flip)%2==0

parity()
seeds=[
    ([1,142642893606655,60913528164882,130512055646139,68733239394119,27002116532487,-31674420887754,4088259764278,-39599152981221,-68733239394119,-27002116532487,125457621197532,-78215039221439,112200946669304,-1734055295169,89032917521667,34313081994709,-29918606772397,200917015950,864521939741,50011572681908,13757956583338,2515216102735,-962960480825,-621234779390,1686389352395,-138896636957,-868547271659],Q(1,10**13)),
    ([1,-806747682782735,15929780903209,-165080927588871,263375217248835,10041292323931,-1719999560141177,69982837037519,-341076294328792,-263375217248835,-10041292323931,7944068086084,685720982522625,-4692414321751327,11807454959138024,-1412511779289474,-32674365247372,2340609876334627,-12008335500593,3422625273133,58120313283604,14970713423371,-32612722194615,3200536142382,1600635813558,925418829001,-4341403698,745165225896],Q(1,10**13)),
    ([-1,-56288290090486,-29555594672217,47110547613026,-57767565381625,-52173950550086,33347403546470,-34013018092344,-4633899857945,57767565381625,52173950550086,22197594405762,11173321695441,-21186141692674,-8333082919067,-22843784405955,5098233174706,40862748298905,20163992628418,-31279363379313,-36036159460371,66798278980846,1035235335371,58161640197135,503942302371,8344116811821,-21479006774205,86563818019735],Q(4,10**6)),
    ([-1,-311928539648604,233245301889471,-1174810035704608,-123438991938340,-11696067842342,243437170089211,-230794909226803,1002658355861330,123438991938340,11696067842342,82986097666108,69385749641429,22605080327020,-181708512417981,124284696612873,19863804406562,-689683445788075,-20587867188834,-9284309499684,-38966107519613,37276912633423,33587798920812,-936840414982,5829166469610,-15148694913763,-10019247569240,-8474583764864],Q(2,10**11)),
    ([1,-263970683437758,-82824947957142,321159121216601,-200570458740851,-36461508778369,-119975513570906,-78813533720988,212952016398115,200570458740851,36461508778369,685378271162266,-283093181967111,3821545175921195,-126081743606231,-5069128417849927,-864279688000050,627086539327085,16645214716630,-33621022198530,43676208446238,33235347724872,-18889160631017,13820102875007,-9682000536258,4046079371361,-10690897167079,3738546632360],Q(8,10**10)),
    ([1,12862880218258,215213055622618,-118282833194769,91985610039479,14211471986996,-70744529680663,6492269441353,-16008588378087,-91985610039479,-14211471986996,2961911552761,81651612990590,-55801426990500,69172556355628,-21769222327281,3576711355260,17155630943783,-5224813204378,7639841139278,35466326694830,32271705559563,6022502033876,-26088099855462,26416411232070,18207892945070,17240268852422,-8691757597799],Q(1,10**7)),
    ([-1,30297270730371,18962804902167,40962638968348,99730499532088,28601825474393,80647318908928,67253096981012,77704593308224,-99730499532088,-28601825474393,101475861255230,-2014135886032,131600513012578,34724689593989,122702768387407,27078968553218,8739250363618,-7464481081833,5078885465869,-36374608947676,28954392691078,-38695889890463,5183765996884,3397035736401,1818745423192,4302774494886,6731729372771],Q(8,10**9)),
]
heads=[witness(*p) for p in seeds]
assert [a[2] for a in heads]==[-1,1,1,-1,-1,1,1]
for i,(_,_,_,I) in enumerate(heads):
    for _,_,_,J0 in heads[:i]:
        assert I[1]<J0[0] or J0[1]<I[0]
print('exact contraction and guards passed, |q| intervals pairwise disjoint')

if '--cross' in sys.argv:
    from flint import fmpq_poly as Poly
    import a_orientation as ao
    X=Poly([0,1])
    def raw(t):
        a=[ao.QQ(int(z.p),int(z.q)) for z in t]+[ao.QQ(0)]*4
        return Poly([Q(u.numerator,u.denominator) for u in ao.ordered(a)[0]])
    def gates(t):
        A,B,chi,d,f,t6,t5,t3,a,b,omega,alpha,v8,v6,v5,v4,v3,v2,v1,v0,q,j,n4,n2,n1,r12,r8=t
        C=X**8+A*X**6+B*X**5+chi*X**3
        T=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
        e=X**4+a*X**2+b*X
        def inE(p):
            return p.degree()<=4 and not p[3]
        z=A*B/4-chi/2
        assert inE(C-(X**4+(A/2+1)*X**2+(B/2+z)*X)*(X**4+(A/2-1)*X**2+(B/2-z)*X))
        def lift(src,L,V):
            assert V.degree()<=8 and not V[7]
            w=V-V[8]*C
            k,l=L[2],L[1]
            h=chi-A*l-B*k+2*k*l
            assert h
            p4=(l*w[6]+k*w[5]-w[3])/h
            E=p4*X**4+(w[6]-(k-A)*p4)*X**2+(w[5]-(l-B)*p4)*X
            out=(src+E)*L+(V[8]-p4)*C
            rem=src*L+V-out
            assert inE(E) and inE(rem)
            return out+rem
        L=X**4+(d-A)*X**2+(f-B)*X
        assert lift(C,L,T-C*L)==T
        M=lift(T+omega*C,e,Poly([v0,v1,v2,v3,v4,v5,v6,0,v8]))+alpha*T
        N=q*T+j*C+Poly([0,n1,n2,0,n4])
        Y=(M-N)*(M+N)+r12*T+r8*C
        assert Y==raw(t) and [Y[i] for i in tags]==[g(*t) for g in F]
    for v,D,sg,I in heads:
        gates(v)
        for i in range(27):
            # Exact centered derivative on polynomials of degree <=6.
            dr=Poly([])
            for a,b0 in ((1,45),(2,-9),(3,1)):
                p=v[:];q=v[:]
                p[i]+=a;q[i]-=a
                dr+=b0*(raw(p)-raw(q))/60
            assert all(dr[j]==D[k,i] for k,j in enumerate(tags))
    print('seven original A readouts, actual six gates and 7 x 27 original columns verified')
