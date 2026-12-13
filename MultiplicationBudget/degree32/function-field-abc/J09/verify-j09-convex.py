"""MF-25 J09: uniform convex G cut and two unrestricted coefficient axes.
Python 3.11+, python-flint 0.9.0. Optional --cross uses pinned sources.
"""
import sys
from flint import fmpq as Q,fmpq_poly as P
if not __debug__:raise RuntimeError('assertions must be enabled')
p=P([0,1])
def sg(x):return int(x>0)-int(x<0)
def primitive(p):
    n=p.numer()
    return [int(v)//int(n.content()) for v in n] if n else []

def chain(F,G):
    # Signed Euclidean chain; each renormalization is positive.
    a,b=F,G%F
    seq=[a]
    while b:
        seq.append(b)
        a,b=b,P(primitive(-(a%b)))
    assert a.degree()==0
    return seq

def var(v):
    signs=[sg(x) for x in v if x]
    return sum(a*b<0 for a,b in zip(signs,signs[1:]))
def index(F,G):
    a=chain(F,G)
    return var([p.leading_coefficient()*(-1)**p.degree() for p in a])-var([p.leading_coefficient() for p in a])
def positive(F):
    assert F[0]
    a=chain(F,F.derivative())
    return var([p[0] for p in a])-var([p.leading_coefficient() for p in a])
def ta(F,G=1):
    return index(F,F.derivative()*G)

# Ascending coefficients. n,m,F,g apply just to x=100,y=51,z=1, tau=1.
cache={'B': ['-1/16', '0', '0', '-7/32', '-1/8', '1/16', '-1/64'],
 'M1': ['-1/192', '-1/64', '-123/512', '1051/1536', '41/256', '-17/1536', '-1/192', '3/2048', '-1/2048'],
 'E': ['47/3', '0', '-37'],
 'Y': ['2725', '423', '-6993', '1737'],
 'n': ['6375', '66670/3', '88615/6', '22481/8', '611/24', '47/12'],
 'm': ['625', '1500', '-1305/2', '8675/4', '5379', '23409/8', '3899/8'],
 'F': ['-100', '0', '-6528', '0', '-104', '120', '25'],
 'g': ['0', '0', '-180', '0', '-26112', '-31544', '248', '-40', '5'],
 'g51': [1611146498187683171575325, 0, -53419106057951861327754900, 15237680967571898652786864,
         1020811455830335287290196528, -2366902246009243398421859712, -1963659957663797195043972096,
         37720044484478751504744440064, -241993111992528541993385443200, 915294342100615295774094590976,
         3556672272998705496949725086208, -20323268521912618003567396730880, 20230605251183590859628117098496,
         104279453147323448925271940726784, -324793871610018742141734323478528, -121463595643656111192656496230400,
         1243781244649293855395207038746624, -533257768941819373262956339003392, -2147217109351134815042118974767104,
         2239924361204462671934465494745088, 91685333509472966998679801561088, -1642674772932919928580686286422016,
         2189927844347197249622688748535808, 160073409722694377306978456174592, -591232269211248526995095122083840,
         -8979619206974054220037828990992384, 27763005494001115260687611049541632, 2764437774976267311266683403894784,
         -53092226127507078753325926190153728, 21417595279923648109768509914873856, 27581017348978223702855605070856192,
         -23611801804405410628112756376600576, 9282531543197305991749597912891392, 7993156588924449719620731936964608,
         -3558737148787191563493249512374272, -5934647521622745702381674884497408, -1392409789262854425106514486231040,
         -1352937681152073549070202428194816, 15741941321686843645259343678406656, -2703240620693549070945614982807552,
         -11364275603001227184913186585313280, 3889036840078162925701409846329344, -270868354919479284452784265494528,
         -54883193767865391782919413956608, -41092658813505032934802833014784, -117785779407626416210437954600960,
         -69499745016252399356248162566144, 290686137024680965589467184234496, 179283216357153104884692387102720, 0,
         -299293788744852740865529265258496, 47345910083931507029575251001344],
 'h51': [397057756494213142005, 311298190737308246748, 57303793650147216796788, 141402088099373859701064,
         -2028542409881628916295232, 4207479466369635541521664, 12455256519894976873180416, -92287849144192929228842496,
         133221393951977558525920128, 180562655844151832555180544, 1325787965117091860607447552,
         18250785781445120329285880832, -15487830356892667568758195200, -42638436561157695273830952960,
         19049958656274909550408298496, -8664025825757228191743688704, -6072992238481089506595127296,
         98087444923482801460367622144, 104165123446751678915431956480, 44634833094502517579405328384,
         -789505839050806587236077928448, -3925800288064041511517087072256, 3523081137853951459003248672768,
         5874873688863682594722551955456, -3500519052994014259916288557056, 2030353582988626892793097224192,
         -7264832155995254690678833152, 660927782322786541381399609344, 591024246252115846721540456448,
         -566123838260472754628198400000, -2317054731741990370157311033344, -5056877965203827013473720598528,
         5135607129597599855213379846144, 8808147301249558816182868377600, -2643374923669143404839522271232,
         383199222432529401163825545216, 29855898444352174231545446400, -24501830092528104626995593216,
         -86776448351824268712732524544, 89080415602911093188494098432, 133821410352562017161371975680,
         43018498881330584876495142912, -170919152915427342947375382528, -298764088091371822175402065920,
         24429404362945428427993251840]}
B,M1,E,Y,n,m,F,g,g51,h51=[P(list(map(Q,row))) for row in cache.values()]
S=[Q(t) for t in [0,0,0,1,2,1,1,Q(-1,32),1,0,Q(3,8),Q(3,4),Q(1,3),1,0,0,1]]
H=S[13]*S[14]-4*S[11]/3
assert H==-1 and B[6]<0 and B.degree()==6 and M1.degree()==8
D=p*B.derivative()-3*B
assert ta(B)==0 and ta(D)==2 and positive(D)==1
assert E.degree()==2 and ta(E)==2 and ta(E,Y)==0
assert g51.degree()==51 and not g51.gcd(g51.derivative()).degree()
assert index(g51,h51)==-7
print('B no real roots, D one positive, L51=-7 and chi=1')
L=M1.derivative()*B-M1*B.derivative()
U=L.derivative()*B-2*L*B.derivative()
crit=50*H*B**3-2*p**3*U
assert (crit.degree(),crit[0],crit.leading_coefficient())==(21,Q(25,2048),Q(1,2097152))
assert positive(crit)==0
print('Convexity: degree 21, no positive root and both endpoint signs positive')
h=[Q(1)]
for i in range(1,10):
    h.append((S[16-i]-sum(h[j]*h[i-j] for j in range(1,i)))/2)
assert h[9]==Q(-7,64)
def sextic(y,z):
    p2=-128*H**2*y+96*H*S[10]-72*H*S[12]*S[14]-36*H*S[13]**2+21*H*S[14]**3
    p4=128*H*z-157*H*S[14]+72*S[12]*S[13]-9*S[13]*S[14]**2-96*S[9]
    return P([100*H**3,0,p2,0,p4,-120*H,25*S[13]])
F0=sextic(50,0)
assert F0[2]==-6400 and F0[6]>24 and abs(F0[5])<125 and F0[0]<0
assert 2*24*3>125 and 2*6000>125*27
assert 21-1+2+7+2+4==35 and 35-5-2-2-8-16==2
print('Uniform F: one root per half-axis. Lower bound I_A>=1.')
# A strictly even-index subdomain with no eligible K>0 root at all.
A=Q(51,4)+Q(737,12)*p-p**2/4
N=A*B+p*M1
assert N.degree()==9 and positive(N)==0
js=(ta(D,D.derivative()*N)+ta(D,D.derivative()*N*p))//2
assert js==1
assert F==sextic(51,1)
assert (n.degree(),m.degree(),F.degree(),N.degree())==(5,6,6,9)
assert -ta(n,p*n.derivative()*m)==-1 and ta(F,p*F.derivative()*g)==0
assert 429*S[14]-462-1386*51**2<0
assert 35-1+2==36 and 18-6==12
print('x=100,y=51,z=1: nu=0, J*=1, J5=-1, J6=0; uniform I_A>=12 nearby')
def mcoeff(v):
    return [625+0*v,1500+0*v,1440*v**3+600*v+Q(2775,2),
            1440*v**3+1620*v**2+5280*v+Q(29075,4),
            432*v**3+1134*v**2+Q(9027,2)*v+Q(18381,2),
            Q(31305,8)+987*v,Q(5027,8)+141*v]

# The universal sextic discriminant support has 246 terms.
def support():
    from flint import fmpz_mpoly_ctx
    from functools import lru_cache
    ctx=fmpz_mpoly_ctx.get(tuple('c'+str(i) for i in range(7)))
    c=ctx.gens();Z=ctx.constant(0)
    m=list(c[::-1]);dm=[(6-i)*m[i] for i in range(6)]
    M=[[Z]*j+m+[Z]*(4-j) for j in range(5)]
    M+=[[Z]*j+dm+[Z]*(5-j) for j in range(6)]
    @lru_cache(None)
    def det(cols):
        if not cols:return ctx.constant(1)
        row=M[11-len(cols)]
        return sum(((-1)**j*row[k]*det(cols[:j]+cols[j+1:])
                    for j,k in enumerate(cols) if row[k]),Z)
    # disc = -Res(m,m')/c6; subtract one from the last exponent.
    terms=det(tuple(range(11))).to_dict()
    assert len(terms)==246 and all(k[6]>0 for k in terms)
    def wt(k,v):return sum(a*b for a,b in zip(k,v))-v[6]
    assert max(wt(k,[0,0,3,3,3,1,1]) for k in terms)==25
    assert min(wt(k,[3,3,1,0,0,0,0]) for k in terms)==6
support()
def mz(z):return P(mcoeff(-Q(z)))
Dsc=P([]);basis=P([1])
for j in range(26):
    u=mz(j)
    assert u.degree()==6
    Dsc+=(u.discriminant()-Dsc(j))*basis/basis(j)
    basis*=p-j
d19,rem=divmod(Dsc,(8*p-15)**6)
assert not rem and d19.degree()==19 and ta(d19)==3
assert d19(Q(15,8)) and d19(Q(5027,1128))
for l,r in [(-3,-2),(1,Q(17,10)),(Q(447,100),Q(448,100))]:assert d19(l)*d19(r)<0
assert Q(17,10)<Q(7,4)<Q(15,8)<2<Q(5027,1128)<Q(447,100)
samples=[-3,0,Q(7,4),2,Q(447,100),5]
assert [ta(mz(j)) for j in samples]==[0,2,4,4,4,2]
assert 429-462*(-3)-1386*50**2<0
assert 35-3-2-2-8-12==8 and 35+1-2-2-8-16==8
print('Sextic discriminant: deg<=25, ubiquitous sixth power, residual degree 19.')
print('m real roots over the six z intervals: 0,2,4,4,4,2; uniform I_A>=4.')

if '--cross' in sys.argv:
    import a_index_zero as az
    # Unrestricted S0,S1,S2,R0..R13 must not alter B,M,D,L51 or chi.
    slots=[7,8,9]+list(range(22,35))
    for h0 in [az.pp,az.qq,az.dd,az.bb,az.Mer,az.Ber]:
        assert all(not h0.derivative(i) for i in slots)
    for h0 in (az.E,az.Y):
        assert all(az.names[i] not in h0.free_symbols for i in slots)
    assert az.Mer.degrees()[5]<=3 and az.sp.Poly(az.N,az.x).degree()==5
    sy=az.sp
    s10,s12,s13,s14=[az.names[i] for i in (17,19,20,21)]
    r11,r13,r14,r15=[az.names[i] for i in (30,32,33,34)]
    b,a=az.names[5:7]
    assert not sy.expand(az.gg.symbols(2*az.Aer)-r11-(a-s14)*r13-(b-s13)*r14-(s14**2-s12-a*s14)*r15)
    HH=sy.Symbol('H')
    FF=sy.Poly(sy.fraction(az.F)[0],az.x)
    assert FF.degree()==6 and all(FF.nth(i)==0 for i in (1,3))
    assert FF.nth(6)==25*r15*s13 and FF.nth(5)==-120*HH*r15
    assert FF.nth(0)==100*HH**3*r15
    assert not sy.expand(FF.nth(2)+128*HH**2*r14-r15*(96*HH*s10-72*HH*s12*s14-36*HH*s13**2+21*HH*s14**3))
    pt=dict(enumerate(S[:15]+[Q(0)]*8+[Q(100),Q(0),Q(1),Q(51),Q(1)],7))
    ar=az.setup(pt)
    assert list(ar[4:])==[A,B,p*M1,D,N]
    assert [b0(pt,H) for b0 in az.build]==[n,m,F,g,E,Y]
    assert [primitive(h0) for h0 in az.lcalc(pt,pretty=True)]==[cache['g51'],cache['h51']]
    ray=az.ray.signed(S[:15],az.pp,az.dd,az.bb,az.qq,51)
    assert ray==(3,4,1,-7)
    terms=az.intervals(pt)
    terms[1]=ray[-1]  # upstream intervals() uses its example's +5
    assert terms==[1,-7,0,1,-1,0,1,0,0] and az.total(pt)==(18,terms)
    print('Universal A,M,F supports and signed source rows pass. L51 cross:',ray)
    print('Reference terms:',terms,'(specialization, not a genericity claim)')

    # Normalize R15=1, then translate the sextic to u*.
    zvar=r13
    m0=sy.expand(az.M.subs(r15,1))
    n0=sy.expand(az.N.subs(r15,1))
    assert m0.subs(az.x,0)==625 and n0.subs(az.x,0)==125*r14
    assert all(az.names[i] not in m0.free_symbols for i in [7,8,9,*range(22,32),33])
    dy=sy.Poly(m0,az.x)
    degrees=[sy.Poly(dy.nth(i),zvar).degree() for i in range(7)]
    assert degrees==[0,0,3,3,3,1,1]
    s11=az.names[18]
    a0=2*zvar*s13-5*s11+2*s13*s14
    for j,k in enumerate((3,3,1)):
        der=sy.diff(m0,az.x,j).subs(az.x,-5/(2*s13))
        assert not sy.rem(der,a0**k,zvar,domain='EX')
    mm=m0.subs({az.names[i]:sy.Rational(str(t)) for i,t in pt.items() if i!=32})
    assert not sy.expand(mm-sum(sy.Rational(str(t))*az.x**j*(-zvar)**i for j,h in enumerate(mcoeff(p)) for i,t in enumerate(h)))
    dc=sy.discriminant(mm,az.x)
    assert not sy.expand(dc-sum(sy.Rational(str(t))*zvar**i for i,t in enumerate(Dsc)))
    print('Universal sextic jets and direct symbolic discriminant match.')
