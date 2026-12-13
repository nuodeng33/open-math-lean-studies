"""MF-25 J08. Uniform even-index A coverage over a 16-coordinate cylinder.
Default: offline with python-flint 0.9.0; --cross uses pinned synthesis.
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

# A,B,M already Laurent-cleared, B=p^3 B_Laurent. Only g51,h51 have
# had positive content removed; the other rows have their true scales.
cache={'A': ['1/12', '-7/4'],
 'B': ['-1/432', '0', '-1/64', '7/16', '3/32', '1/48', '-1/64'],
 'M': ['0', '-5/13824', '17/13824', '-1991/55296', '1999/3072', '205/2048', '19/768', '-1/6144', '1/1024', '-1/2048'],
 'n': ['125', '-390', '-480', '-238', '-78', '-12'],
 'T': ['0', '300', '240', '48'],
 'm': ['625', '1500', '1680', '-9280', '-12180', '-5016', '-680'],
 'F': ['-100/27', '0', '-155/9', '0', '-70/3', '40', '25'],
 'g': ['0', '-100/27', '-20/3', '-155/9', '-575/9', '1082/3', '170/3', '35/3', '5'],
 'rt': ['0', '0', '0', '0', '0', '-512/3'],
 'e': ['-48', '0', '-37'],
 'y': ['-3584', '-1296', '-2664', '1737'],
 'g51': [-1069582109765, 0, -1997645050920, -154985496440560, -779110590008880, 6562072177992096, 13328912103921240,
         -333399602340073728, -154609725076298832, 2607586739214161920, -19692600678701983872, -94035914516548844544,
         -298806171281618198784, -517168643001091172352, -386622110107504439808, -617713068344743555072,
         -1309224292867684265472, 2093868052012719194112, -25991808321656689664, -17159669708991710404608,
         34226434916443790622720, 237878647949452221775872, 448284620808259241177088, 398330518150707968802816,
         171683258039783645388800, 2210111181875955105792, -175452879898023346618368, -212724360417662999461888,
         -58059706289603177152512, 277540008447340805357568, 1918222226427872456343552, 4082827314005251112042496,
         3631111328069768457682944, 1226842808438979943202816, 13280473333840611115008, 1378391522624192643072,
         173149020404948654882816, 166012906470265942179840, -314131439781274993557504, -885737354984986819690496,
         -1512511879384939298291712, -1613757530567746227535872, -650316981064491943854080, 8937717867337004089344,
         -8744835310039276191744, 13716508720147573243904, -7224187675941367971840, -8349139600126651662336,
         -40213382104801238581248, -71648412128395313283072, -61626164003292397436928, -45111963191952604659712],
 'h51': [-3655055495, 1351509646190, 5116602391100, -79034644486820, -236937963259780, -153487284320904,
         -20645782610000, 7299917088374832, 54694660323276912, 342475236384867936, 1861201777276120352,
         5892686219247431808, 1952483593868163648, -62700696425676245376, -193463490747797053184,
         -278330071599830008064, -221639962888860373248, -180892020615111551488, -342231406407460702720,
         -687597987171723597824, -1290460576817745050624, -820364082689919875072, 6871285498912010407936,
         27047472644896042848256, 42257597632831452434432, 32127955346224323207168, 10583383108117044977664,
         -644553312189320429568, -3975417796016406216704, -4698121842323530088448, 772501207348881850368,
         16807461275787585191936, 46366028688474786234368, 74013383288065440350208, 59680459291740722823168,
         18800285462199145332736, 55379954833560698880, 88295995411758317568, 258922881921941766144,
         -112722233350084886528, -897373718576422191104, -2787364409932987236352, -3412298764777582231552,
         -3321923176168150794240, -1256943904496057057280]}
A,B,M,n,T,m,F,g,rt,e,y,g51,h51=[P([Q(t) for t in v]) for v in cache.values()]
D=p*B.derivative()-3*B
V=p*B
N=A*B+M
W=N.derivative()*V-N*V.derivative()
assert (B.degree(),D.degree(),N.degree(),V.degree(),W.degree())==(6,6,9,7,15)
assert all(q[0] for q in (N,B,D,W))
assert B[0]<0 and B[6]<0 and not N.gcd(V).degree()
assert ta(B)==ta(B,p)==2
assert ta(D)==ta(D,V)==2
assert ta(W)==ta(W,V)==3
print('B: two positive roots. D: two, W: three real roots, all on V>0.')
print('N+xV: at most two eligible roots for every real x; J*=0 and Jcut>=-4.')
assert g51.degree()==51 and not g51.gcd(g51.derivative()).degree()
assert index(g51,h51)==-5
assert e.degree()==2 and ta(e)==0
assert not e.gcd(y).degree()
assert (n.degree(),T.degree(),m.degree(),F.degree(),g.degree())==(5,3,6,6,8)
assert n[0]>0 and not T[0] and m[0]>0
assert n[5]<0 and m[6]<0
def cuts(A,B,C,jumps):
    # A fixed roots; at each, sign of p A' (B+x C).
    slope=p*A.derivative()*C
    assert A[0] and ta(A)==2 and ta(A,slope)==0
    for s,(lo,hi) in zip((1,-1),jumps):
        for t,desired in ((lo,-1),(hi,1)):
            h=C*(B+t*C)
            assert ta(A,h)+s*ta(A,h*slope)==2*desired
cuts(m,n,T,[(-3,-2),(0,1)])
cuts(F,g,rt,[(1,Q(5,3)),(Q(5,3),2)])
print('J5=1+2*ind(alpha-,alpha+); J6=2*ind(beta-,beta+).')
print('Four cuts in (-3,-2),(0,1),(1,5/3),(5/3,2), respectively.')
S=[Q(0)]*3+[Q(1)]*12+[Q(0),Q(1)]
R=[Q(0)]*13+[Q(1)]*3
hh=[P([1])]
for i in range(1,10):
    hh.append((S[16-i]-p*R[16-i]-sum((hh[j]*hh[i-j] for j in range(1,i)),P([])))/2)
f=hh[9]
assert (f[9],f[8],f[7],f[0])==(Q(-715,65536),Q(-429,4096),Q(-1419,4096),Q(7,32))
assert 21-1-2+5-2+1+4==26 and 13-4-7==2
print('Z9>=-7. Generic I_A>=2+epsilon with parity epsilon; x=1 is even.')

if '--cross' in sys.argv:
    import a_index_zero as az
    # Check the unused coordinates, homogeneous weights, and x-pencil
    # directly against the unspecialized source, not the samples below.
    free=[7,8,9]+list(range(22,30))+[31]
    for h in [az.pp,az.qq,az.dd,az.bb,az.Mer,az.Ber,az.Aer]:
        assert all(not h.derivative(i) for i in free)
        if h is not az.Aer:assert not any(h.derivative(i) for i in range(22,35))
    for j,h in enumerate([az.N,az.M,az.F,az.G,az.E,az.Y]):
        assert all(az.names[i] not in h.free_symbols for i in free)
        a,b=az.sp.fraction(h)
        poly=az.sp.Poly(a,az.x,*az.names[22:])
        assert set(sum(v[int(j>=2):]) for v in poly.monoms())==[{5},{7},{1},{1},{0},{0}][j]
        assert poly.degree(az.names[30])==[1,0,0,1,0,0][j]
        if j==0:
            assert az.sp.Poly(a.diff(az.names[30]),az.x).degree()<=3
            assert not a.diff(az.names[30]).subs(az.x,0)
    assert az.Aer.derivative(30)*2==1
    assert az.Aer.derivative(31)==0
    for xx in (0,1):
        pt=dict(enumerate(S[:15]+R[3:],7))
        pt[30]=Q(xx)
        ar=az.setup(pt)
        assert ar[0]==Q(-1,3) and ar[1]==1
        assert list(ar[4:])==[A+xx*p,B,M,D,N+xx*V]
        assert [b(pt,ar[0]) for b in az.build]==[n+xx*T,m,F,g+xx*rt,e,y]
        assert [primitive(h) for h in az.lcalc(pt,pretty=True)]==[cache['g51'],cache['h51']]
    # intervals() has a hardcoded 5 in the L51 slot for the upstream
    # example. It is -5 here: replace it by an actual bivariate check.
    ray=az.ray.signed(S[:15],az.pp,az.dd,az.bb,az.qq,51)
    assert ray==(3,2,-1,-5)
    a=az.intervals(pt);a[1]=ray[-1]
    assert a==[-1,-5,2,0,1,0,0,0,-1] and az.total(pt)==(12,a)
    print('Source supports, rescalings and cache checked. ray.signed:',ray)
    print('x=1 reference signed terms (not a genericity claim):',a)
