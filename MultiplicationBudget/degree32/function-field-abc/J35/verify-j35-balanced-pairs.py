"""J35: five low coefficients. Raw gate inversions, norm-isolated fold, all minors."""
import sys
from pathlib import Path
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
    if key=='W':
        W=q*C+u4*X**4+u2*X**2
        Y=C*(M*M-2*X*W-u1*W*W+s[21]*C+V)+s[26]*M
    elif key=='B':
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

from flint import fmpq_poly as P, nmod_mat
from itertools import combinations
import math
base=[2,-2,3,10,1,-2,1,1,3,2,-3,2,1,2,4,-3,2]
k,j=Q(219145,96),Q(1563233,96)
assert math.isqrt(int(k.p*k.q))**2!=int(k.p*k.q)
def red(x,p=101):
    v=Q(x)
    return int(v.p)*pow(int(v.q),-1,p)%p
def prod(x,y):
    a,b=x;c,d=y
    return (a*c+k*b*d,a*d+b*c)
def sub(x,y):
    return (x[0]-y[0],x[1]-y[1])
def norm(x):
    return x[0]**2-k*x[1]**2
def positive(x):
    a,b=x
    return sig(a) if a*a>=k*b*b else sig(b)
def point(z,w):
    return list(map(Q,base+[0,z,z,z*j/k,0,0,0,0,1,w]))
def basis(x):
    vals=(Q(1),Q(0))
    acc=[Q(0),Q(0)]
    for i in range(len(x)):
        acc=[u+x[0]*v for u,v in zip(acc,vals)]
        x=[b-a for a,b in zip(x,x[1:])]
        vals=prod(vals,(Q(-i,i+1),Q(1,i+1)))
    return tuple(acc)
def jac(F): return [[g.derivative(i) for i in range(27)] for g in F]
def mat(D,x): return Mat([[g(*x) for g in row] for row in D])
def getdisc():
    BF=bcmap('B')[0]
    jacb=jac(BF)
    # Each row has degree <=2 in u4,u2,u1, and only 3 rows can involve w.
    assert all(all(sum(m[18:21])<=2 and m[26]<=1 for m in f.monoms()) for f in BF)
    assert sum(any(m[26] for f in row for m in f.monoms()) for row in jacb)<=3
    allD=[]
    for w in (0,1,-1,2):
        allD.append(basis([mat(jacb,point(z,w)).det() for z in range(55)]))
    m0,Dp,Dm,D2=allD
    m1=tuple(t/2 for t in sub(Dp,Dm))
    m2=sub(sub(Dp,m0),m1)
    assert all(u+2*v+4*t==z for u,v,t,z in zip(m0,m1,m2,D2))
    d=sub(prod(m1,m1),tuple(4*v for v in prod(m0,m2)))
    assert positive(d)>0 and norm(d)>0 and red(norm(d),7) in [3,5,6]
    assert red(k)==45**2%101
    m=[(red(u)+45*red(v))%101 for u,v in (m0,m1,m2)]
    assert m[2] and (m[0]+45*m[1]+45**2*m[2])%101==0 and (m[1]+90*m[2])%101
    print('fold degree 2; norm(disc) mod 7',red(norm(d),7),'; mod101 raw polynomial',m)
    def side(w):return positive(tuple(a+b*w+c*w*w for a,b,c in zip(m0,m1,m2)))
    l,r=Q(30572),Q(30573)
    assert side(l)*side(r)==-1
    for _ in range(125):
        t=(l+r)/2
        if side(l)==side(t):l=t
        else:r=t
    assert side(l)*side(r)==-1 and r-l<Q(1,10**37)
    print('chosen root in (30572,30573); dyadic left numerator at 2^125',l.p*(2**125//l.q))
    return l
w0=getdisc()
C=P([1,-2,1,10,3,-2,2,0,1])
M=P([2,-3,4,2,1,2,-3,22,2,3,1,0,1])
assert M[7]==C[3]+C[6]*M[9]+C[5]*M[10]-2*C[6]*C[5]
X=P([0,1]);L=X**4+X**2
U2=k*L**2+2*j*X*L+(j*j/k)*X**2
F0=U2-k*C
assert F0.degree()==5
Y=C*(M*M-U2+w0)+M
assert Y[30]==4 and Y[27]==68
def conormal(D):
    a,d=D.transpose().nullspace()
    assert d==1 and a[26,0]
    return [int(a[t,0]/a[26,0]) for t in range(27)]
def mod(M):return nmod_mat([[red(x) for x in row] for row in M.tolist()],101)
def check_angles():
    b=point(45,45)
    c=list(map(Q,base+[0,F0[5]/2,F0[3]/2,0,-k,-F0[4],-F0[2],-F0[1],45-F0[0],1]))
    FB=bcmap('B')[0]; FW=bcmap('W')[0]
    assert all(red(u(*b))==red(v(*c)) for u,v in zip(FB,FW))
    Db=mod(mat(jac(FB),b)); Dw=mod(mat(jac(FW),c))
    assert Dw.det()
    Dc=nmod_mat([u[:20]+u[21:] for u in Dw.tolist()],101)
    lb=conormal(Db);lc=conormal(Dc)
    assert lb[:5]==[40,28,96,74,70] and lc[:5]==[97,63,69,6,28]
    minors=[(lb[i]*lc[h]-lb[h]*lc[i])%101 for i,h in combinations(range(5),2)]
    assert minors==[6,13,31,87,25,51,10,15,80,36]
    print('B/C conormal; all low pairs',lb[:5],lc[:5],minors)
    if '--cross' in sys.argv:
        import abc_real_signs as ac, c_wall_duals as cd
        ac.common()
        for typ in (1,2,4):
            ell=cd.normal(typ)
            v=[ell[i] for i in tags[:5]]
            print('generic wall',typ,'low normals mod101',v)
            assert all(v)
check_angles()
SEEDS=[
[
[23635905421,-22790672259,94414538530,-82016414696,-4050213258,14889424308,-141224867374,43789845187,132016414696,29050213258,37592094213,95683035931,-65324127183,35839900675,29548884935,-25440900058,-39608949391,2560938051,-3827449230,-2543265542,14074324604,-14873580761,-3270451608,1334801673,-302417743,1070418943,-74267708],
[2972605278,-9621097991,96029734809,-39412585765,2435165205,-8342967920,-73781054443,15759075819,89412585765,22564834795,19185106999,41054705050,-12093706274,25516210765,-1431533645,-10633191023,-2247660582,2367948575,-5543615821,-3312141624,23854954327,-11271934896,-3668372650,-69932572,11508741,2054839053,325455135],
[29227802938,163451319671,-138067435286,127958852373,-48799477332,-44448549593,-88074361829,117713656732,-77958852373,73799477332,48346328853,76408923966,8961588178,55997528392,102473757709,-33077994070,-99182858978,2445105480,-6308953299,140768570,25439928930,20319507233,-12757370273,-9015307003,2167420843,-1498953749,-1305413474],
[61373978919,-54221998346,34167418466,51483133860,95990290346,48491401479,398053703,8859962946,-1483133860,-70990290346,1647229616,24116334175,98697013734,-1409516485,5589290138,25863449,4196122984,3190634444,-3142801050,5164569984,27099692305,-14582368659,13403091562,9259264237,6467056667,1618046018,2033558096]],
[
[50555872812,71169223020,7836303279,104226974965,1311642360,4991141480,32279750668,24722063594,-10584611510,18027491192,-1360962648,-56897903,-11083276132,-3982764361,-1322030308,7647619150,1693479123,2139657267,729744803,10102880995,17280148742,-11167150972,-11351896656,-1214834265,-10597128019,1921184545,3397849537],
[28528637721,-141905166857,27867450615,25111396597,70445305153,-22636918739,-32585994248,35735681139,95952583429,6986177150,48009678239,-2423038731,29289848664,18577926819,-9631254547,4460679577,4283612254,-2667580675,6968050337,8932632968,11192802860,-2187397275,23663222776,-11133291079,-1541227818,2607749944,570817833],
[-21054051539,69653214051,34684565021,-3725153103,58196943343,38990435897,-38639318141,60527025770,-9826607025,14583504447,-36255215797,8523283459,-25891973953,9136449673,27886674089,-11004196225,8863418415,-57712694,-27886103364,-17749997951,5477077681,-5410283889,-43752485550,17279604087,-16721209876,8249860460,-7189204738],
[2961413542,82708427863,-40803979114,26528779142,4586958325,-93954171020,10067228622,48519293229,-16354213932,44694523559,15710701751,29386617165,25109437692,18171247082,-38840503337,91995923435,34376384909,82006026427,80794491431,-7152934011,38389366592,38779140646,-43088381446,-39725708965,-39871997458,105221620031,46140502085]],
[
[-81773300194,50653006405,-147750428304,-45934765616,139243073596,-1571856143,22237064603,90886650097,-326503203,144394311543,94818509424,13293160120,128529747184,73283985517,40175332626,-11281575974,84212028088,54893370260,99257004748,-150068544644,-15387096215,-46082281807,-427250919578,32831488244,-148339204343,-769013285009,-170354944921],
[24527938510,-78845233318,4116538297,47442856165,14436565741,8965902687,-20652073318,37736030745,64422616659,19065820352,17028558125,5083365017,11326256407,6489220109,-8289983209,-11972049532,6544062112,26718802329,20630223463,-14555128217,4099263218,68061442,4051119713,-245069854,3360046736,2924883060,-6277174462],
[39790870601,82141018639,86769321940,93193339123,14736988306,44814658978,68368530027,30104564699,-16070509320,-22394953433,1644109987,16874994366,-11757019154,2338944010,-15220267527,3706578443,-551230675,5982537135,-28663025771,-13836958972,-63667816775,7790029405,-5640849944,41817581434,-2376858498,-1477847523,-20930783428],
[23500983293,137758634113,-12281775901,68682021088,53739241080,-10739372987,34185543919,38249508354,-43879317057,27336752936,19423968356,-14028523899,-18903781542,-6032559174,8253369064,9455383860,6936299063,13710813835,25407239205,-9037595933,-5783893421,-1111246532,-2242216534,2382780229,404833402,-623313145,-340032767]]
]
def balanced():
    # scaled y = Y(2 X)/2^32; interval for w adds less than 10^-37 in each coordinate.
    assert max(abs(C[i])/2**(32-i) for i in tags)<1
    y=[Y[i]/2**(32-i) for i in tags]
    assert y[-1]==1 and y[tags.index(27)]==Q(17,8)
    delta0=Q(1,10**10)
    assert all(abs(Y[i])+2**(32-i)*delta0<Q(7,3)**(32-i) for i in tags)
    assert all(abs(Y[i])-2**(32-i)*delta0>Q(199,100)**(32-i) for i in [27,30])
    assert Q(199,100)*Q(3,7)>Q(17,20) and Q(17,20)**29>Q(4,10**7)
    delta=delta0
    global F,J,guards
    for key,seeds in zip('ABC',SEEDS):
        F,guards=amap() if key=='A' else bcmap(key)
        J=jac(F)
        symmetry(key)
        pos=20 if key=='A' else 17
        iv=[]; res=[]
        for s in seeds:
            H,err,ma,v,D,w=check(y,s,delta)
            r=delta*2*w[pos]
            z=v[pos]
            assert abs(z)>r
            if key!='B': assert z>r
            assert all(abs(z-z0)>r+r0 for z0,r0 in iv)
            iv.append((z,r));res.append((H,err))
            if '--cross' in sys.argv: cross(key,v,D)
        assert len(iv)==4
        print(key,'four boxes: rH <',1+int(10**8*max(t[0] for t in res)),'x 10^-8; residual <',
              1+int(10**28*max(t[1] for t in res)),'x 10^-28; 1e5*centres truncated',[int(t[0]*10**5) for t in iv])
    print('largest weighted pair ratio > 17/20; outside all J15 boxes')
    print('balanced raw A/B/C open lower bounds 8/4/8, before extra sheets; not full counts')
balanced()
