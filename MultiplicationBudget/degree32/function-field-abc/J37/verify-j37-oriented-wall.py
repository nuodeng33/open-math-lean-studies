"""J37: rational B orientation wall / C wall incidences, zero A index, raw inverse boxes."""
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
def bcmap(key):
    ctx=CT.get(['s'+str(i) for i in range(27)]+['X'],ordering='lex')
    s=ctx.gens()
    X=s[27]
    A,B,c4,chi,c2,c1,c0,d,f=s[:9]
    C=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
    M=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7
    M+=sum(t*X**i for t,i in zip(s[9:17],(8,6,5,4,3,2,1,0)))
    q,u4,u2,u1=s[17:21]
    U=q*C+u4*X**4+u2*X**2+u1*X
    V=s[22]*X**4+s[23]*X**2+s[24]*X+s[25]
    if key=='B':
        U+=s[21]
        Y=C*(M*M-U*U)+V*(M+U)+s[26]*C
    else:
        assert key=='C'
        Y=C*(M*M-U*U+s[21]*C+V)+s[26]*M
    hp=chi-A*(f-B)-B*(d-A)+2*(d-A)*(f-B)
    rx=CT.get(['s'+str(i) for i in range(27)],ordering='lex')
    def coeff(P,i=0):
        return rx.from_dict({m[:-1]:v for m,v in P.to_dict().items() if m[-1]==i})
    assert not coeff(Y,31) and coeff(Y,32)==1
    return [coeff(Y,i) for i in tags],[coeff(g) for g in (hp,q,B)]

def sig(z):
    return int(z>0)-int(z<0)

def grid(x,p=10**27):
    return Q(x.p*p//x.q,p)
def lip(f,v,r,k,w):
    # absolute-coefficient majorant differentiated at |v|+r*w.
    a=[abs(x)+r*y for x,y in zip(v,w)]
    b=Q(0)
    for m,c in f.to_dict().items():
        z,d,d2=abs(c),0,0
        for x,y,ex in zip(a,w,m):
            for _ in range(ex):
                z,d,d2=z*x,x*d+y*z,x*d2+2*y*d
        b+=d if k==1 else d2
    return b
def check(target,seed,delta):
    def lin(v):
        D=Mat([[d(*v) for d in row] for row in J])
        f=Mat([[g(*v)-t] for g,t in zip(F,target)])
        return D,f
    v=[Q(t,10**11) for t in seed]
    D,f=lin(v)
    for _ in range(3):
        step=D.solve(f)
        v=[grid(t-step[j,0],10**48) for j,t in enumerate(v)]
        D,f=lin(v)
    D,f=lin(v)
    B=D.inv()
    rows=B.tolist()
    b=B*f
    w=[max(Q(1,1000),sum(map(abs,u))) for u in rows]
    w=[Q((z*10**6).p//(z*10**6).q+1,10**6) for z in w]
    r=2*delta
    h0=[lip(g,v,r,2,w) for g in F]
    H=max(sum(abs(e)*b0 for e,b0 in zip(row,h0))/w0 for row,w0 in zip(rows,w))
    err=max(abs(b[i,0])/w[i] for i in range(27))
    margin=min(abs(g(*v))/lip(g,v,r,1,w) for g in guards)
    assert err<delta/100 and r*H<Q(49,100)
    assert margin>r
    assert all(sum(map(abs,u))<=wi for u,wi in zip(rows,w))
    return r*H,err,margin,v,D,w

def symmetry(key):
    if key=='A':
        odd=(1,2,4,6,7,9,14,16,18,24)
        flip=(20,21,22,23,24)
    else:
        odd=(1,3,5,8,11,13,15,20,24)
        flip=(17,18,19,20) if key=='C' else ()
    for i,g in zip(tags,F):
        for m in g.monoms():
            assert (sum(m[j] for j in odd)-i)%2==0
            assert sum(m[j] for j in flip)%2==0

def cross(key,v,D):
    # Evaluate upstream ordered charts without any elimination formula.
    def raw(u):
        if key=='A':
            a=[ao.QQ(int(z.p),int(z.q)) for z in u]+[ao.QQ(0)]*4
            return [Q(z.numerator,z.denominator) for z in ao.ordered(a)[0]]
        a=u+[Q(0)]*4
        return old.b_output(a) if key=='B' else old.output(a,-1)
    y=raw(v)
    assert len(y)==33 and y[32]==1 and y[31]==0
    assert [y[i] for i in tags]==[g(*v) for g in F]
    for i in range(27):
        ans=[Q(0)]*27
        for j,r in ((1,45),(2,-9),(3,1)):
            p=v[:];q=v[:]
            p[i]+=j;q[i]-=j
            yp=raw(p);ym=raw(q)
            ans=[oldval+r*(yp[l]-ym[l]) for oldval,l in zip(ans,tags)]
        assert all(a==60*D[l,i] for l,a in enumerate(ans))

if '--cross' in sys.argv:
    import a_orientation as ao
    import tail_signs as old

from flint import fmpq_poly as P,nmod_mat
from itertools import combinations
B0=[Q(x) for x in '-2 4 2 6 -2 0 3 -7 -5 -13/2 11/2 81/2 139/8 64 20657855/555712 -444895299/1111424 1228239197/2222848 0 1 -1 -1184539237/8891392 0 0 0 0 -28002 0'.split()]
C=P([3,0,-2,6,2,4,-2,0,1])
M=P(list(reversed(B0[10:17]))+[4,B0[9],-5,-7,0,1])
def red(x,mod=101):
    x=Q(x)
    return int(x.p)*pow(int(x.q),-1,mod)%mod
from flint import fmpq_mat as Mat
X=P([0,1])
def pt(z):
    A,B,E4,E0,T2,T1,T0=z
    y=C*M*M
    k=(y[30]-3*A)/2;l=(y[29]-3*B)/2
    d=A+k;f=B+l
    T8=(y[28]-E4-d*d-2*A*d)/2
    mu=T8-E4-k*A
    chi=(y[27]-2*(A*l+B*k)-2*d*f-2*A*f-2*B*d)/3
    h=chi-A*l-B*k+2*k*l
    W=P([mu,l,k,0,1])
    V=P([E0,0,0,chi,E4,B,A,0,1])
    for i in (26,25):
        V+=X**(i-24)*(y-W*W*V**3)[i]/3
    I=(y-W*W*V**3)[24]/2
    T=V*W+I*X**4
    p11=(y-T*T*V)[23]/3
    alpha=p11/h
    T+=p11*X**3+P([T0-T[0],T1-T[1],T2-T[2]])
    def hi(m):
        q=C*m*m-V*T*T-p11*T*X**11
        p10,p9=q[22],q[21]
        p7=(E4-A*A-alpha)*p11+B*p10+A*p9
        p8=q[20]-p10*d
        P0=P([0]*7+[p7,p8,p9,p10,p11])
        return P0,(C*m*m-V*T*T-P0*T)[19]
    e=hi(M)[1]
    assert hi(M+X**2)[1]-e==C[5]-B
    assert hi(M+X)[1]-e==C[6]-A
    m=M-e/(C[5]-B)*X**2
    P0,zero=hi(m)
    assert not zero
    assert (C*m*m-V*T*T-P0*T).degree()<=18
    return V,W,T,P0,m,alpha,h,I
def linear(z):
    V,W,T,P0,m,alpha,h,I=pt(z)
    slots=[3]+list(range(5,19))
    # unknowns v0_C, beta_C, then omega P 6..0, r8, C boundary Wc and remaining Vc
    cols=[-C,-m]+[T*X**i for i in range(6,-1,-1)]+[V,2*C*C*X,2*C*X**5,2*C*X**3,-C*C,-C*X**4,-C*X**2,-C*X]
    y=C*m*m-V*T*T-P0*T
    Mx=Mat([[g[i] for g in cols] for i in slots])
    rhs=Mat([[y[i]] for i in slots])
    return Mx,rhs,cols
if '--cross' in sys.argv:
    import b_beta_orientation as bo
    from tail_signs import boundary
    import abc_real_signs as ac
def solve(z,beta=Q(-28002),vc0=Q(-6423417)):
    V,W,T,P0,m,alpha,h,I=pt(z)
    W0,D0,cols=linear(z)
    A=Mat([row[2:] for row in W0.tolist()])
    rhs=Mat([[l[0]-row[0]*vc0-row[1]*beta] for l,row in zip(D0.tolist(),W0.tolist())])
    vals=[a[0] for a in A.solve(rhs).tolist()]
    P1=P0+P(list(reversed(vals[:7])))
    rw,z8,z4,z2,v8,v4,v2,v1=vals[7:]
    Y=V*T*T+P1*T+rw*V
    Yc=C*(m*m-2*X*(z8*C+z4*X**4+z2*X**2)+v8*C+v4*X**4+v2*X**2+v1*X+vc0)+beta*m
    assert (Y-Yc).degree()<=4 and not (Y-Yc)[3]
    cw=B0[:14]+[m[2],m[1],m[0],z8,z4,z2,Q(0),v8,v4,v2,v1,vc0,beta]+[(Y-Yc)[i] for i in (4,2,1,0)]
    tri=T-W*V
    assert tri.degree()<=4 and tri[3]==P1[11]
    ww=[V[i] for i in (6,5,4,3,2,1,0)]+[W[i] for i in (2,1,0)]+[tri[i] for i in (4,2,1,0)]
    ww+=[alpha,P1[10],P1[9]-alpha*V[6]*h,P1[8],0,0,P1[4],0,P1[2],P1[1],P1[0],rw,0,0,0,0,0]
    if '--cross' in sys.argv:
        out=bo.out(ww,read=True)
        for pos,l in [(18,6),(19,5),(21,3)]:ww[pos]=out[5][l]-P1[l]
        assert P(bo.out(ww))==Y==P(boundary(cw,1))
    return Y,cw,ww,A.det()
def modtest(cw,ww):
    cc,bb=map(lambda a:list(map(red,a)),(cw,ww))
    yy=bo.out(bb)
    assert all((i-j)%101==0 for i,j in zip(boundary(cc,1),yy))
    m=ac.fastmat(bb,bo.out)
    mc=ac.fastmat(cc,lambda t:boundary(t,1))
    assert m.det() and mc.det()
    lb=ac.lam(nmod_mat(m.tolist()[:-1],101))
    lc=ac.lam(nmod_mat(mc.tolist()[:20]+mc.tolist()[21:],101))
    assert lb[30] and lc[30]
    I=[3,5,6,7,8]
    mbn=[lb[i] for i in I];mcn=[lc[i] for i in I]
    minors=[(lb[i]*lc[j]-lb[j]*lc[i])%101 for i,j in combinations(I,2)]
    assert all(mbn+mcn+minors) and minors==[64,49,57,14,74,79,52,94,11,89]
    d,r=ac.candidate(lc,1)
    assert d==0 and r
    p=ac.src.divide(ac.data(cc)[1],ac.data(cc)[0])[1][6]%101
    assert (p,r,int(m.det()),int(mc.det()))==(67,67,13,84)
    for typ in (1,2,4):ac.pencil(lb,lc,yy,typ)
    print('mod101',mbn,mcn,minors,'det',int(m.det()),int(mc.det()),'piv',r,p)
z=[Q(a,10**8) for a in [-51986902,531208844,-1332237002,31505293514,85891413832,36602915390,-161128884533]]
def other():
    global C,M
    C0,M0=C,M
    V,W,T,a,m,al,h,I=pt(z)
    e=X**4+C[6]*X**2/2+C[5]*X/2
    rows=[3]+list(range(5,19))
    def degree15(cols):return red(Mat([[g[i] for g in cols] for i in rows]).det())
    orig=[T*X**i for i in range(6,-1,-1)]+[V]
    tail=[-C*C,-C*X**4,-C*X**2,-C*X]
    for j in (1,2):
       cols=orig+[2*C*C*X**j,2*C*X**(4+j),2*C*X**3]+tail
       assert degree15(cols)=={1:37,2:40}[j]
    C=C+(C[6]*C[5]/2-C[3])*X**3
    M=M+(C[3]-6)*X**7
    V,W,T,a,m,al,h,I=pt(z)
    orig=[T*X**i for i in range(6,-1,-1)]+[V]
    tail=[-C*C,-C*X**4,-C*X**2,-C*X]
    choices=[2*C*C*e-2*T*X**8,2*C*e*X**2,2*C*e*X,-C*X**3]
    for j in range(4):
       cols=orig+[g for i,g in enumerate(choices) if i!=j]+tail
       assert degree15(cols)==[16,42,92,68][j]
    C,M=C0,M0
    print('three marked incidence charts: 15-minors mod101 = 37,40,16')
other()

Y,cw,ww,d0=solve(z)
assert red(d0)==37 and not ww[30] and not cw[20]
assert C[3]-C[6]*(M[9]-C[5])-C[5]*(M[10]-C[6])+2*(M[9]-C[5])*(M[10]-C[6])==98
assert red(ww[3]-ww[0]*ww[8]-ww[1]*ww[7]+2*ww[7]*ww[8])
if '--cross' in sys.argv:
    modtest(cw,ww)

def target_labels(Y):
    S=X**16
    for p in range(14,-1,-1):S+=X**p*(Y-S*S)[16+p]/2
    R=Y-S*S
    return dict(enumerate([S[i] for i in range(15)]+[R[i] for i in range(3,16)],7))
def idx(f,h):
    a,b=f,f.derivative()*h%f
    z=0
    while b:
        if (a.degree()+b.degree())%2:
            z+=sig(a.leading_coefficient())*sig(b.leading_coefficient())
        v=(-(a%b)).numer()
        a,b=b,P(v)/v.content() if v else P([])
    assert a.degree()==0
    return z
def indcheck():
    p=pt
    values=[-1,5,6,0,-3,2,-2,-2,-1]
    pair=az.total(p)
    print('terms',pair,flush=True)
    assert pair==(0,values)
    s0=[p[i] for i in range(7,22)]
    assert az.ray.signed(s0,az.pp,az.dd,az.bb,az.qq,51)==(3,6,1,5)
    assert az.intervals(p)==values
    print('L51 independently 5; all terms checked by intervals')
    ar=az.setup(p)
    gg=[ar[5],ar[7],ar[8]]
    assert [x.degree() for x in gg]==[6,6,9]
    assert all(x[0] and not x.gcd(x.derivative()).degree() for x in gg)
    for x in az.gparts(p,ar):assert not ar[8].gcd(x).degree()
    assert not ar[8].gcd(ar[5]).degree()
    n,m,f1,g1,e,y=[b0(p,ar[0]) for b0 in az.build]
    assert [x.degree() for x in (n,m,f1,e)]==[5,6,6,2]
    assert all(x[0] and not x.gcd(x.derivative()).degree() for x in (n,f1,e))
    for i in (22,24,25,27):
        assert all(az.names[i] not in f.free_symbols for f in [az.N,az.M,az.F,az.G,az.E,az.Y])
        assert not any(f.derivative(i) for f in [*az.gg.eqs,az.pp,az.qq,az.dd,az.bb,az.Mer,az.Aer,az.Ber])
    print('I_A=0, all rational sign guards checked')
pt=target_labels(Y)
assert pt[20] and pt[33]>0 and pt[34]<0
if '--cross' in sys.argv:
    import a_index_zero as az
    az.idx=idx  # same signed Euclidean remainders; remove positive content
    indcheck()

SEEDS=[
[
[-8871563261,24536030160,-12481881807,-23100380919,-21779863889,-22607538493,12079529797,1411377351,-65788507970,10668752777,-41034022682,27071194641,-11241032951,6189679928,819422699,-497262426,-353509515,-13722601,-752185,-1632798,619718231,271337659,52807805,-131682048,-106774004,482175,-1766511],
[-67355152643,-55018583508,21884232125,-82650763693,-26775950706,146433519,-445053855,266606083,-6238125195,15664839594,2851818492,-6773108705,-1900005181,602890075,-185804530,57535068,48927712,-14203707,-948424,1741800,1237700017,-10652352,414632944,-23746125,63954924,26512,-394900],
[-94337445386,-15379778444,-2820922903,-46189521209,-21577625081,-22259529465,-3486058383,-290726885,-42699367680,10466513970,-16984225364,-1503840225,-870918426,-7576691,-617171042,-386379598,-216530901,18155608,-12472007,28862983,16519121552,-4817692160,-263442105,38695540,18628979,25138985,-5667320],
[-70058293649,-1068902023,6009240631,-51080226771,18900736342,-9835935365,-5173807661,-2821434418,-37808662118,-30011847453,-10082148046,-7996034401,7840083797,-3533215960,3646321275,-371141631,523289045,504629402,264232856,226636060,47696967546,-2149874774,-212437057,-776716279,131024031,259640748,-13740835]],
[
[-24680202004,67880415829,-14689030802,15713343368,14502560058,-11853556409,11108532792,-76548787887,-45051319026,-105723975,8032480877,7869994843,2720247404,-2761657254,-2287775343,-301098316,406504651,-1173776598,1618976566,118700871,131099645,788731719,-256696168,200276711,138712681,-105376890,-2445],
[-45939475756,74248453245,6654156275,-24379136533,10424554762,5274496594,-1806949289,-65919151011,-48235337734,-14595922144,15980353814,5256791397,-3975102578,-6064158200,-1601033248,4950424777,4327849623,17255953727,5540395265,-10403913290,-5284210907,-1602688230,657347360,629249363,13704252,-768244249,322734416],
[-45703979466,22546553149,-26502768592,-10798519418,-5324114950,-20551329414,713968787,-66036899156,-22384387686,2006273956,-1119463394,4211575566,-1106092864,-3888842845,-4404774957,2316268822,-10588162,22276935918,6745524707,2332116223,6822791595,2269676996,-622068979,706463979,539377137,443862314,79213941],
[-30650929688,3794015640,-26803771051,-2940453173,-23328762357,-10664870659,-5793292280,-73563424045,-13008118931,4536866100,3586836652,2018709468,191734606,-4597850122,-946758112,99930282,3176453410,-25859664562,-15156167760,-2278803745,-4774865843,-2648662710,1013833431,484456848,764787548,571920052,198374706]],
[
[-169258745352,-393355766,45431767941,-17491704245,38021274275,15934538067,-12338116910,-4259516213,-10914433228,10724535678,19747973,-2925813308,1169078534,106794464,-275185835,-645835884,215946885,3999681960,-3023977821,-3146881033,54107509,-33652919,-82033913,-935579,3980554,-42475695,60940102],
[-40240476523,-114094353940,-30466553323,8891911717,44390317641,22021684587,9531180764,-68768650628,45936065859,4655548146,12274533037,920191220,-4685651474,2096106902,215130945,-710213788,286648791,1398689762,332184409,-731220332,-294587017,12511424,11840204,-12361667,287650,-1015035,-25477814],
[111689921945,2736849032,53910186415,22484707391,7553906706,10021935402,-4634173401,-144733849861,-12479535627,70699334992,-20838177224,17008188619,3743015694,-17637040521,2919877285,8865275302,2439021876,13449111435,-30253264506,9596492881,-6668621283,1521290768,-3745047238,828270478,-681052319,339735537,1016142019],
[-46239245127,53485394486,13991938811,-19423227686,3555043798,7582108908,-2886154143,-65769266325,-37853808354,-18294422904,8987076532,4790738719,-910648030,-2394123432,-755292905,1064593288,1051218464,11328260488,-274677044,-4027376973,-2886317911,30669617,112513119,49211957,-4076895,32252870,-100787950]]
]
def balanced():
    y=[Y[i]/3**(32-i) for i in tags]
    delta=Q(1,10**18)
    assert all(abs(Y[i])+3**(32-i)*delta<Q(401,100)**(32-i) for i in tags)
    assert all(abs(Y[i])-3**(32-i)*delta>Q(284,100)**(32-i) for i in [28,30])
    assert Q(284,401)>Q(7,10) and Q(7,10)**29>Q(4,10**7)
    global F,J,guards
    for key,seeds in zip('ABC',SEEDS):
        F,guards=amap() if key=='A' else bcmap(key)
        J=[[g.derivative(i) for i in range(27)] for g in F]
        symmetry(key)
        pos=20 if key=='A' else 17
        iv=[]; res=[]
        for s in seeds:
            H,err,ma,v,D,w=check(y,s,delta)
            r=delta*2*w[pos]
            z=v[pos]
            assert abs(z)>r
            if key!='B': assert z>r
            if key=='A': assert D.det()<0
            assert all(abs(z-z0)>r+r0 for z0,r0 in iv)
            iv.append((z,r));res.append((H,err))
            if '--cross' in sys.argv:
                cross(key,v,D)
                if key=='A':
                    u=[ao.QQ(int(a.p),int(a.q)) for a in v]+[ao.QQ(0)]*4
                    assert ao.compare(u)==-Q(1,131072)
        assert len(iv)==4
        print(key,'raw inverse boxes: rH <',1+int(10**9*max(t[0] for t in res)),'x 10^-9; residual <',
              1+int(10**27*max(t[1] for t in res)),'x 10^-27; 1e5*centres truncated',[int(t[0]*10**5) for t in iv])
    print('weighted ratio > 7/10; direct A/B/C 8/4/8; A half-difference positive, all four reduced determinants negative')
balanced()
