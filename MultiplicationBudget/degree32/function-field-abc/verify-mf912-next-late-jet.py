"""Replay §912 from the previously checked §909/§910 generators.

The first run includes independent early F,G,Z and first-late F4,F7
surrogates. The second includes F6,F9,kappa, with kappa p-weight 2.
Both retain all original low terms through the maximum p-row division
plus the requested output order, and assert nine-row residual zero.
Theorem (original strict A-secondary front of §868 only).
Exclude 4/5 <= m < 1 with h > (8*m-4)/3, 4*m+3*h < 8,
and 4*h+m/2 < 6, retaining every original guard. In particular,
the allowed h=4/3 is covered for every 8/9 < m < 1.

Proof. Write delta=h-m, beta=3*m+4*delta, e=h-m/2 and
f0=2-e. The first exact jet through p^8 has only closed coefficients:
with F,G,Z=a^2 times independent stars and normalized first-late
z4,z7=a^2*p^2 times independent stars, this simultaneously kills
the early coefficients ap^r*E for r=4,...,8 and the first-late
ap^r*z for r=4,...,6 on the closed early axis. The second jet
through p^5 uses the same late scaling for F6,F9,kappa. It kills
their closed ap^r*z for r=1,2,3. The angle change due to each
late surrogate belongs to (a^3), by the full late a factor, the
surrogate's p^2 factor, and exact angular p^2 division. Since the
closed early target angular sensitivity belongs to (a) and the
late surrogate terms already have a^2, this does not affect
the a^3 readout. This is the fixed-early-moving-angle coefficient
conversion, not an assumption of fixed D in the jet calculation.

The resulting late linear pieces are (a^5*p^2,a^5*p^3,a^2*p^4,
a*p^7,a*p^4*E)*z for the first two, and (a^2*p,a*p^4,a*p*E)*z
for the second group. Early error is in (a^3*p^3,a^2*p^4,
a*p^9)*E + a*p^4*E^2. Using the real normalized source weights
from §§909–911, the new first-late gap above beta is 4-8*m+3*h > 0.
The new second-late gap is 6-h-9*m/2 > 6-6*m > 0.
The ap^9*E early gap is 2+4*h-13*m/2 > (25*m-20)/6 >= 0.
The a^2*p term in the second group still requires 4*h+m/2<6;
mixed terms gain f0>m. The quadratic gain in §911 still requires
4*m+3*h<8. Other first-late linear terms, the angular displacement
gain and the strict true omitted-tail estimates in §§909–911
apply unchanged (in particular 2*m+4*h < 6+3*m/2 < 15/2).
The actual normalized target keeps its nonzero closed leading
coefficient -73*U*a^3*p^4/12, contrary to the original equations.

Strict boundary guards and other charts are unresolved. No global
B-degree or parity claim is made.
"""
from pathlib import Path
from subprocess import run
from sys import executable, argv
from tempfile import TemporaryDirectory

FIRST = "MF888_RECENTERED_C_TABLE {(3, 8): -18633559*U/2430, (3, 7): -1952669*U/1620, (3, 6): -172663*U/1080, (3, 5): -223*U/9, (3, 4): -73*U/12}"
SECOND = "MF888_RECENTERED_C_TABLE {(3, 5): -223*U/9, (3, 4): -73*U/12}"

def replace_once(s, a, b):
    assert s.count(a)==1, a
    return s.replace(a,b)

def main(scope):
    for name, raw0, raw1, jet0, jet1, expected in (
        ("mf909-AK-next-late-order",9,10,7,8,FIRST),
        ("mf910-AK-second-late-axis",6,7,4,5,SECOND),
    ):
        source=scope/name
        gen=replace_once((source/"generate.py").read_text(),f"<={raw0}]",f"<={raw1}]")
        scout=replace_once((source/"scout.py").read_text(),f"na,np=3,{jet0}",f"na,np=3,{jet1}")
        tail="\nassert value(polys[8],vals)=="
        assert scout.count(tail)==1
        scout=scout.split(tail)[0]+"\n"
        with TemporaryDirectory() as wd:
            wd=Path(wd)
            (wd/"generate.py").write_text(gen)
            (wd/"scout.py").write_text(scout)
            for path, args in ((wd/"generate.py",[scope]),
                (scope/"mf698-q-falls-generic"/"high.py",[])):
                run([executable,path,*args],cwd=wd,stdout=open(wd/"generate.log","ab"),check=True)
            result=run([executable,wd/"scout.py",scope],cwd=wd,check=True,
                       capture_output=True,text=True)
            assert result.stdout.strip().splitlines()[-1]==expected, result.stdout
            print(name,expected,flush=True)

if __name__=="__main__":
    main(Path(argv[1]).resolve() if len(argv)>1 else Path(__file__).resolve().parent)
