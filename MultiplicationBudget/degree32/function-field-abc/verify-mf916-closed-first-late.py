"""Original A-secondary front: exclude h=4/3, 1<=m<28/27 (§868 guards).

In the seven recovered rows, take E=0 and independent first-late
F4=a^3 z4, F7=a^3 z7. For the regular target C-b*T, the entire
a^0,a^1,a^2 coefficients vanish over the rational function field
in p,D,l and both late variables. The pivot at the center is a unit.
Substitution of the regular l from the eighth row T=0 preserves
divisibility by a^3 before the separate actual-angle comparison.

Use earlier exact low-p coefficients and all-source bounds (§§906–913).
For actual E the first-late linear errors are in
(a^5*p^2,a^3*p^4,a*p^4*E)*z; the pure first-late quadratic
gains (a^3,a^2*E). Mixed late quadratic and cubic terms have the
old a^2 factor. Put delta=h-m, e=h-m/2, f=2-e, z=4-3m,
w=6-e-3m, beta=4h-m. The list below verifies the remaining
early, secondary, angle, tail and original geometric margins.
It is strict at m=1 and nonnegative at 28/27 (two ties), hence
strict on the half-open ray. This is no claim at 28/27 or about
global B parity. Run on the existing function-field-abc directory.
"""
from fractions import Fraction as Q
from pathlib import Path
from subprocess import run
from sys import executable, argv
from tempfile import TemporaryDirectory

def once(s,a,b):
    assert s.count(a)==1,a
    return s.replace(a,b)

def margins(m):
    h=Q(4,3); p=h-m; e=h-m/2; f=2-e; z=4-3*m
    w=6-e-3*m; v=4*h-m
    return [m,p,3*m-2*h,4-m-2*h,z,w-z,4-2*h,
        *(t-v for t in (z+5*m+2*p,z+3*m+4*p,z+m+4*p+f)),
        *(t-v for t in (w+2*m+p,w+m+4*p,w+m+p+f)),
        *(t-v for t in (2*z+3*m,2*z+2*m+f,z+w+2*m,3*z+2*m)),
        *(t-v for t in (3*m+3*p+f,2*m+4*p+f,m+9*p+f,m+4*p+2*f)),
        *(4-2*h+t-v for t in (3*m+3*p,m+4*p+f)),
        *(t-(v+3*m) for t in (Q(8),10-e))]

def main(scope):
    assert all(x>0 for x in margins(Q(1)))
    end=margins(Q(28,27))
    assert all(x>=0 for x in end)
    assert [i for i,x in enumerate(end) if x==0]==[9,11]
    gen=(scope/"mf910-AK-second-late-axis/generate.py").read_text()
    gen=once(gen,"early={}","early={v:0 for k,v in ys.items() if k not in (3,4,7)}")
    gen=once(gen,"keep=[(e,c) for e,c in out.items() if sum(i*j for i,j in zip(e,weight))<=6]",
                 "keep=list(out.items())")
    gen=once(gen,"full-with-Y9-Y10-second-late.pkl","full-axis.pkl")
    code=(scope/"mf890-AK-actual-moving-angle-strip/scout.py").read_text()
    code=once(code,"mf824-q-falls-low-D-fixed.pkl","full-axis.pkl")
    code=once(code,"not in (2,3,5)","not in (2,3,4,5,7)")
    code=once(code,"frozen={F:0,G:0,Z:0}",
        'z4,z7=symbols("late4 late7")\nfrozen={F:0,G:0,Z:0,ys[4]:a**3*z4,ys[7]:a**3*z7}')
    start=code.index("from sympy import sympify")
    end=code.index("diff0=",start)
    code=code[:start]+code[end:]
    code+='\nassert v==0 and v2==0\nprint("PASS MF916 full a^0,a^1,a^2, arbitrary p,D,l,z4,z7")\n'
    with TemporaryDirectory() as tmp:
        wd=Path(tmp)
        (wd/"generate.py").write_text(gen)
        (wd/"audit.py").write_text(code)
        for f,args in ((wd/"generate.py",[scope]),
                       (scope/"mf698-q-falls-generic/high.py",[]),
                       (wd/"audit.py",[scope])):
            run([executable,f,*args],cwd=wd,check=True)
    print("PASS MF916 ray 1 <= m < 28/27, h=4/3",flush=True)

if __name__=="__main__":
    main(Path(argv[1]).resolve() if len(argv)>1 else Path(__file__).resolve().parent)
