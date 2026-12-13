"""J36: zero A index near a common B fold and C wall; simultaneous true inverses."""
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
U=P([0,B0[20],-1,0,1])
f0=U*U-C
Y0=lambda beta:C*(M*M-U*U)+beta*M
def red(x,mod=101):
    x=Q(x)
    return int(x.p)*pow(int(x.q),-1,mod)%mod
import math
beta=-28002
def raw(v):
    c=P(list(reversed(v[:7]))+[0,1])
    m=P(list(reversed(v[10:17]))+[v[3]+v[0]*v[8]+v[1]*v[7]-2*v[0]*v[1],v[9],v[8],v[7],0,1])
    u=c*v[17]+P([v[21],v[20],v[19],0,v[18]])
    s=P([v[25],v[24],v[23],0,v[22]])
    return c*(m*m-u*u+v[26])+s*(m+u)
def detD():
    # exact central 6-node stencil because total degree <=5
    cols=[]
    for i in range(27):
        row=P([])
        for a,r in [(1,45),(2,-9),(3,1)]:
            v=B0[:];u=B0[:];v[i]+=a;u[i]-=a
            row+=r*(raw(v)-raw(u))
        cols.append([row[j]/60 for j in tags])
    def det(w):
        D=Mat(cols)
        for i,m in [(0,2),(1,1),(3,0)]:D[i,m]+=w
        return D.det()
    c,u,v=det(0),det(1),det(-1)
    a=(u+v)/2-c;b=(u-v)/2
    assert a and 4*a+2*b+c==det(2)
    disc=b*b-4*a*c
    assert disc>0 and math.isqrt(int(disc.p*disc.q))**2!=int(disc.p*disc.q)
    return P([c,b,a])
D0=detD()

assert [red(x) for x in D0]==[62,54,61] and red(D0(12))==0 and red(D0.derivative()(12))
assert raw(B0)-Y0(beta)==beta*U
print('raw B fold: irrational simple root in (-355805,-355804), mod 101 residue 12')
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
def target_labels(Y):
    S=X**16
    for p in range(14,-1,-1):S+=X**p*(Y-S*S)[16+p]/2
    R=Y-S*S
    return dict(enumerate([S[i] for i in range(15)]+[R[i] for i in range(3,16)],7))
X=P([0,1])
L,R=Q(-355805),Q(-355804)
assert D0(L)*D0(R)<0
def ptr(w):return target_labels(Y0(beta)+w*C)
pt=ptr(L)
def getf(pt):
    hh=[P([1])]
    for i in range(1,12):
        hh.append(((pt[23-i] if i>1 else 0)-X*pt[35-i]/pt[34]-sum((hh[j]*hh[i-j] for j in range(1,i)),P([])))/2)
    return hh[-3:]
def algebraic():
    p0,p1=ptr(0),ptr(1)
    tau=p0[34]
    f0,g0,h0=getf(p0)
    f1,g1,h1=getf(p1)
    assert f1-f0==-X**2/(4*tau)
    den=X**2;num=4*tau*f0
    # if f(x)=0 then w=num(x)/den(x). Test possible transitions.
    G=den*g0+num*(g1-g0)
    H=den*h0+num*(h1-h0)
    crit=X*f0.derivative()-2*f0
    C9=3*(4*H-2*X*G)**2-50*(X*G)**2
    assert f0.degree()==9 and f0[0]
    barrier=(num-L*den)*(num-R*den)
    for p in [crit,G,C9]:
        f=p//p.gcd(p.derivative())
        cnt=idx(f,1);sg=idx(f,barrier)
        assert not f.gcd(D0[2]*num**2+D0[1]*num*den+D0[0]*den**2).degree()
        print('transition',p.degree(),f.degree(),cnt,sg,flush=True)
        assert cnt==sg
    print('Z9 stable through both sides')
def indcheck():
    p=pt
    values=[-1,5,6,0,-3,2,-2,-2,-1]
    print('terms',az.total(p),flush=True)
    assert az.total(p)==(0,values)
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
    varied=(26,28,29,31)
    for i in varied:
        assert all(az.names[i] not in f.free_symbols for f in [az.N,az.M,az.F,az.G,az.E,az.Y])
        assert not any(f.derivative(i) for f in [*az.gg.eqs[:2],az.pp,az.qq,az.dd,az.bb,az.Mer,az.Aer,az.Ber])
    for f,d in zip(az.gg.eqs[2:],(2,3)):
        assert f.degrees()[3]==d
        for m in f.monoms():
            k=sum(m[j] for j in varied)
            assert k<=1 and not (k and m[3])
    print('G-cut: only constant ell-coefficients vary affinely; cubic gate verified')
    print('index guards and low-slot independence passed')
def highmatch():
    X=P([0,1])
    ids=[30,32,33,34]
    assert [pt[i] for i in range(14,22)]==[-5,-2,-10,-4,0,1,-3,-8]
    assert [pt[i] for i in ids]==[5,-2,5,-1]
    Y=Y0(beta)
    rows=[]
    for j in range(4):
        mm=M+X**(2-j) if j<3 else M
        uu=U+X if j==3 else U
        p=target_labels(C*(mm*mm-uu*uu)+beta*mm)
        rows.append([p[i]-pt[i] for i in ids])
    d=Mat(rows).det()
    print('12 labels: affine 4x4 pivot',d)
    assert d and C[3]-C[6]*(M[9]-C[5])-C[5]*(M[10]-C[6])+2*(M[9]-C[5])*(M[10]-C[6])==98
highmatch()
algebraic()
f,g,h=getf(pt)
c=f.derivative()*(3*(4*h-2*X*g)**2-50*(X*g)**2)
assert (idx(f,c)+sig(pt[34])*idx(f,c*X))//2==-1
print('Z9 = -1')
if '--cross' in sys.argv:
    import a_index_zero as az
    indcheck()

if '--cross' in sys.argv:
    import abc_real_signs as ac
    from tail_signs import output,b_output,boundary
    def run(beta,w):
        bt=list(map(red,B0[:25]+[beta,w,-beta,beta,-beta*U[1],0]))
        cc=list(map(red,B0[:17]+[0,f0[5]/2,f0[3]/2,0,-1,-f0[4],-f0[2],-f0[1],w-f0[0],beta,0,0,0,0]))
        yy=b_output(bt)
        same=lambda a,b:all((u-v)%101==0 for u,v in zip(a,b)) and len(a)==len(b)
        assert same(yy,boundary(cc,1))
        mb=ac.fastmat(bt,b_output)
        assert mb.rank()==30
        mc=ac.fastmat(cc,lambda t:boundary(t,1))
        assert mc.det()
        lb=ac.lam(mb)
        lc=ac.lam(nmod_mat(mc.tolist()[:20]+mc.tolist()[21:],101))
        assert lb[30] and lc[30]
        I=[3,5,6,7,8]
        mbn=[lb[i] for i in I];mcn=[lc[i] for i in I]
        minors=[(lb[i]*lc[j]-lb[j]*lc[i])%101 for i,j in combinations(I,2)]
        assert all(mbn+mcn+minors) and minors==[56,83,13,43,7,62,47,56,21,12]
        ker=ac.lam(mb.transpose())
        pts=[]
        for t in range(6):
            y=b_output([x+t*k for x,k in zip(bt,ker)])
            pts.append((t,sum(i*j for i,j in zip(lb,y))%101))
        fold=ac.interpolate(pts)
        assert fold==[13,0,89,14,82,42]
        d,r=ac.candidate(lc,1)
        assert d==0 and r
        p=ac.src.divide(ac.data(cc)[1],ac.data(cc)[0])[1][6]%101
        assert p
        # E row slots 27..30 are ordered 4,2,1,0; flip all four
        alt=bt[:]
        for i in (18,19,20,27,28,29):alt[i]=-alt[i]
        acp=bt[:21]+[0,0,0,0,w,beta,0,0,0,0]
        acm=alt[:21]+acp[21:]
        dets=[int(ac.fastmat(dt,fun).det()) for dt,fun in ((alt,b_output),(acp,lambda t:output(t,-1)),(acm,lambda t:output(t,-1)))]
        assert dets==[34,69,69] and r==29 and p==67 and int(mc.det())==34
        assert same(yy,b_output(alt)) and same(yy,output(acp,-1)) and same(yy,output(acm,-1))
        for typ in (1,2,4):ac.pencil(lb,lc,yy,typ)
        print('B/C mod101',beta,w,mbn,mcn,minors,'fold',fold,'detW',int(mc.det()),'piv',r,p,'extra',dets)

    run(beta,12)

SEEDS=[
[
[-108935613757,-13432865781,1542675774,-112149870703,746491640,24103248862,8449740260,-1146976706,23260981814,-11857602752,22956748490,4364980440,-1406888744,-146816222,-391050546,105281184,75926448,-10783258,970334,-3717918,1454004161,109426520,30273932,17573361,10294613,-600894,-176790],
[-94982950527,-18416174777,-2175360588,-43658758977,-25134624735,-22971243164,-3645198490,220902700,-45230129912,14023513624,-18502583074,-9762428,-621557649,331927265,-362705632,-312645788,-228955162,8493291,-19962361,27601963,14928538525,-4264893196,-268954404,-16369501,39476848,17028463,-3570385],
[-75849696118,989735693,5460752752,-51275865624,19541105405,-10239892898,-5160267872,-2823368242,-37613023265,-30652216516,-10331352624,-7720482742,7819377056,-3666776453,3800681961,-399089778,527114626,501068681,259729348,231871762,47578678351,-2142874988,-202904778,-778954456,146239886,269227465,-13491715],
[-49440234870,47849734595,-32698112711,-32834310362,3513677805,-14394756436,2124906617,-7362619899,-56054578527,-14624788916,-12003895007,-5166671377,3105514272,935859680,-520980766,1909698445,538750996,3206102,1414159349,325076447,40724549175,-707261690,-371571646,-953292861,-864449044,26720494,-37863420]],
[
[-24971992240,67059180201,-14381747482,14968461184,14201295826,-11381065793,10537397179,-76402892769,-44640701212,-334720089,7803457437,7620075256,2597405252,-2533299170,-2175765814,-325577421,363438833,-1107262555,1435842434,131461572,144106699,717452056,-205841450,179205380,125829037,-88788848,714428],
[-46011275998,74241590875,6820279431,-24518596985,10388456905,5372222534,-1872773958,-65883250890,-48231906548,-14686137117,15999787362,5294718941,-3980210506,-6085610704,-1620222162,4935179117,4341178732,17229989615,5547186029,-10378913198,-5301366533,-1596038265,642040020,637279652,6852926,-770536909,325210900],
[22880199339,-8518842157,-54518865442,-9902879935,-69751750356,2948123081,-34348677706,-100328988559,-6851690033,40626116313,-1720632155,-6025512371,-1847200957,3988211458,3830629757,-4951078639,9667883809,-15249591114,-12414748078,-10919770420,-2959089663,-16951913677,14473867440,16290438881,-1342990922,7060649572,212327809],
[-14348306622,28192955504,-5440891230,13353119348,1586567933,-3608200423,3511158210,-81714735578,-25207588863,-1649984513,866921842,6284733154,727026839,-522034653,-248117066,191265888,-360584235,-2353259419,3782659618,72378601,-873844046,313066851,-41939711,107693039,-95510873,48163954,2853623]],
[
[-169657264651,-463650791,46125391765,-17296398097,37757639679,15818656098,-12380394040,-4060256564,-10879285716,10707096218,62894581,-2906857503,1165960490,86995767,-259028735,-636981345,213401659,3907099801,-2978381979,-3034693996,77431880,-34486957,-75798207,1092087,4344460,-39886561,67159712],
[-40117238590,-114037244013,-30572039622,8547573080,44433305573,22108470048,9687277863,-68830269594,45907510896,4725927015,12177649033,905134556,-4568699519,2036559219,194692595,-634046545,271163780,869453196,346760015,-382149078,-113772015,5203090,6112241,-4252429,260143,-405808,-31721215],
[111735438099,2734455391,53969149429,22484064968,7591207901,10026156154,-4624812693,-144756607938,-12478338807,70728218374,-20850420703,17013369560,3748900290,-17645243408,2917773077,8869672767,2443910984,13450587681,-30269833178,9594825182,-6670580158,1522192930,-3748884661,829278538,-681760184,339456783,1018091731],
[-46088647096,53106882973,14290341566,-19105452283,3433258508,7677592687,-2866012535,-65844565341,-37664552598,-18428833319,8936251671,4831387627,-766097939,-2324418747,-737756202,992601071,977113879,11223449748,-518325547,-3925877723,-2813471556,23848544,107544998,49850698,-1122418,31591293,-94468890]]
]
def balanced():
    left,right=L,R
    for _ in range(128):
        mid=(left+right)/2
        if D0(left)*D0(mid)>0:left=mid
        else:right=mid
    assert D0(left)*D0(right)<0 and right-left<Q(1,10**38)
    Y=Y0(beta)+left*C
    assert max(abs(C[i])/3**(32-i) for i in tags)<1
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
