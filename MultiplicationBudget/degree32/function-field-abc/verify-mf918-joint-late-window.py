"""MF-25 §§917–918: expand the original A-secondary front exclusion.

Retain the original §868 guards and the actual source bounds of
§§909–916. In this chart there is no genuine branch with
1<=m<12/11 and |h-4/3|<=1/40. No claim is made at m=12/11
or for global B parity.

Definitions: p=P/A, a=A; m=v(a), v(p)=h-m, e=h-m/2,
beta=4h-m, f=2-e, z=4-3m, w=6-e-3m. Here f is the early
source lower bound, z the lower bound on normalized first-late
F4/F7, and w the normalized bound for F6/F9/kappa. The normalized
closed moving-angle target has nonzero initial -73*U*a^3*p^4/12.
As in §916, use C-b*T in seven-row recovery, set T=0 in the eighth,
and compare to the actual original angle by the established
4-2h bound.

§917: set early F,G,Z and first-late F4,F7 to zero. Retain F6,F9,
kappa=a^3 times their independent variables. Prove exactly that the
entire a^0,a^1,a^2 coefficients vanish for generic p,D,l and all
three source variables. The pivot is 640 b^4(8D-3U)(l+6p+3)^3
with a unit at the center. As the identity is generic in D,l,
inserting the actual regular eighth-row l and the angle cannot
lose the gain a^3. The pure second-late linear ideal then improves
to (a^3); its mixed early part retains the old a*p*E bound.

§918: keep the independent early F,G,Z=a times stars, and normalized
first-late F4/a^3,F7/a^3=a*p^2 times late stars. The term a*p^4*E*z
then becomes a^3*p^6 times one early and one late star. Exact
nine-row recovery, with the actual Y9 and Y10 and p-unit pivot,
computes the entire rectangle of normalized jets through a^3,p^6.
No late stars appear in the angular response through a^2. The
early normalized C angular derivative already has a factor a
(§§912–913); hence freezing at the early moving angle changes no
mixed readout through a^3. In the recentered jet the complete
target has only its three closed coefficients. This removes the
coefficient a*p^4 in the first-late linear derivative in each
early direction. From the prior ideal a*p^4*E*z its residual terms
are (a^2*p^4*E,a*p^5*E,a*p^4*E^2)*z. The closed first-late,
quadratic/mixed, bulk early and true-angle bounds stay as §916.
The checked raw p cutoff 11 is above output order 6 plus any
normalized row p-division (at most two). The algorithm asserts
all nine rows vanish in the truncated jet ring.

The rational corner check enumerates the resulting strict margins
against beta, or beta+3m for raw omitted sources. At the right
endpoint the sole possible tie is a*p^5*E*z; its affine gap is
6-11*m/2, independent of h. Thus throughout the stated half-open
rectangle the leading term survives, contradicting C=0.
Run using SymPy in this function-field-abc directory.
"""
from fractions import Fraction as Q
from pathlib import Path
from subprocess import run
from sys import executable, argv
from tempfile import TemporaryDirectory

def once(s,a,b):
    assert s.count(a)==1,a
    return s.replace(a,b)

def closed_second(scope):
    gen=(scope/"mf910-AK-second-late-axis/generate.py").read_text()
    gen=once(gen,"early={}","early={v:0 for k,v in ys.items() if k not in (3,6,9)}")
    gen=once(gen,"keep=[(e,c) for e,c in out.items() if sum(i*j for i,j in zip(e,weight))<=6]",
                 "keep=list(out.items())")
    gen=once(gen,"full-with-Y9-Y10-second-late.pkl","full-axis.pkl")
    code=(scope/"mf890-AK-actual-moving-angle-strip/scout.py").read_text()
    code=once(code,"mf824-q-falls-low-D-fixed.pkl","full-axis.pkl")
    code=once(code,"not in (2,3,5)","not in (2,3,5,6,9)")
    code=once(code,"frozen={F:0,G:0,Z:0}",
        'z6,z9,zk=symbols("late6 late9 lateKappa")\nfrozen={F:0,G:0,Z:0,ys[6]:a**3*z6,ys[9]:a**3*z9,K0:a**3*zk}')
    start=code.index("from sympy import sympify")
    end=code.index("diff0=",start)
    code=code[:start]+code[end:]
    code+='\nassert v==0 and v2==0\nprint("PASS MF917 full a^0,a^1,a^2, arbitrary p,D,l,z6,z9,zk")\n'
    with TemporaryDirectory() as tmp:
        wd=Path(tmp)
        (wd/"generate.py").write_text(gen)
        (wd/"audit.py").write_text(code)
        for f,args in ((wd/"generate.py",[scope]),
                       (scope/"mf698-q-falls-generic/high.py",[]),
                       (wd/"audit.py",[scope])):
            run([executable,f,*args],cwd=wd,check=True)

def gaps(m,h):
    p=h-m; e=h-m/2; f=2-e; z=4-3*m; w=6-e-3*m; b=4*h-m
    return [m,p,3*m-2*h,4-m-2*h,z,w-z,4-2*h,
       *(x-b for x in (z+5*m+2*p,z+3*m+4*p,
                   z+2*m+4*p+f,z+m+5*p+f,z+m+4*p+2*f)),
       *(x-b for x in (w+3*m,w+m+p+f)),
       *(x-b for x in (2*z+3*m,2*z+2*m+f,z+w+2*m,3*z+2*m)),
       *(x-b for x in (3*m+3*p+f,2*m+4*p+f,m+9*p+f,m+4*p+2*f)),
       *(4-2*h+x-b for x in (3*m+3*p,m+4*p+f)),
       *(x-(b+3*m) for x in (Q(8),10-e))]
def check_gaps():
    for m in (Q(1),Q(12,11)):
        for h in (Q(4,3)-Q(1,40),Q(4,3)+Q(1,40)):
            a=gaps(m,h)
            assert a[10]==6-11*m/2
            assert all(v>0 or (i==10 and m==Q(12,11) and v==0) for i,v in enumerate(a))
    print("PASS all four exact rectangular corners; only ap^5 E z ties at m=12/11")

def first_mixed(scope):
    base=scope/"mf909-AK-next-late-order"
    gen=once((base/"generate.py").read_text(), "<=9]", "<=11]")
    solve=(base/"scout.py").read_text()
    solve=solve[:solve.index("\nassert value(polys[8],vals)==")]
    solve=once(solve,"F:a**2*ef,G:a**2*eg,Z:a**2*ez","F:a*ef,G:a*eg,Z:a*ez")
    for u in ("j4","j7"):
        solve=once(solve,f"a**5*p0**2*{u}",f"a**4*p0**2*{u}")
    solve=once(solve,"na,np=3,7","na,np=3,6")
    solve+="""
for (ai,pi),z in vals[-1].items():
    if ai<=2:
        assert not z.has(j4,j7)
from sympy import Rational
assert value(polys[8],vals)=={(3,4):-73*U/12,(3,5):-223*U/9,(3,6):-172663*U/1080}
print('PASS first-late mixed and angle jets at full a^3,p^6',flush=True)
"""
    with TemporaryDirectory() as tmp:
        wd=Path(tmp)
        (wd/"generate.py").write_text(gen)
        (wd/"audit.py").write_text(solve)
        for f,args in ((wd/"generate.py",[scope]),
                       (scope/"mf698-q-falls-generic/high.py",[]),
                       (wd/"audit.py",[scope])):
            run([executable,f,*args],cwd=wd,check=True)

if __name__=="__main__":
    scope=Path(argv[1]).resolve() if len(argv)>1 else Path(__file__).resolve().parent
    check_gaps()
    closed_second(scope)
    first_mixed(scope)
