"""MF-25: whole-p suppression of first-late and early degree-one response.

This retains the original §868 regular A-secondary-front guards and
the actual source lower bounds of §§909–918. It excludes the triangle
1<=m<h<=4/3 of that chart; it does not address the unscaled p-unit
wall m=h or the global parity question.

Put p=P/A, a=A, m=v(a), h=v(P), e=h-m/2, beta=4h-m.
Use f=2-e for early inputs E=(F,G,Z), z=4-3m for the normalized
first-late link F4/F7, and w=6-e-3m for each second-late link.
As in §§916–918, seven-row regular recovery gives C-bT, where
T is the eighth equation. Solve that regular equation and compare
the actual angle using the established displacement >=4-2h.

Keep E=a times three independent variables and normalized first-late
F4/a^3,F7/a^3 independent. The actual low polynomial remainder is
untruncated, including Y9/Y10. Over the rational function field in
p,D,l,b,U and the independent sources, the full a^0,a^1,a^2 responses
of C-bT vanish. In particular the terms ap^9*E and ap^5*E*z left by
previous finite jet checks are absent, and indeed the entire
a-linear first early derivative and a-linear mixed early/first-late
derivative are identically zero, before choosing D or l. Regular
substitution of their actual values cannot restore these terms.
The old first mixed ideal (a*p^4*E)*z is reduced to
(a^2*p^4*E,a*p^4*E^2)*z. Keep the old remaining early terms.

For cubic and higher normalized late terms, the generic old a^2
bound persists; all-first terms gain a^3 at E=0 by the whole
response calculation §916 (not merely selected quadratic terms).
Subtracting the E=0 coefficient gives an a^2*E bound. Terms with
at least one second-late argument have valuation at least
2m+2z+w. These bounds account for pure and mixed higher terms,
since w>z>0 in the triangle. Use §917 for closed second-late
linears and the previous true-angle and omitted-source bounds.

All relevant affine gaps are nonnegative at the three vertices
(1,1),(1,4/3),(4/3,4/3), and all strictly positive at (1,4/3).
Every point with m<h has a positive coefficient at that vertex.
Thus the primary term -73*U*a^3*p^4/12 survives and contradicts C=0.
"""
from fractions import Fraction as Q
from pathlib import Path
from subprocess import run
from sys import argv, executable
from tempfile import TemporaryDirectory

def sub(s,a,b):
    assert s.count(a)==1,a
    return s.replace(a,b)

def gaps(m,h):
    p=h-m; e=h-m/2; f=2-e; z=4-3*m; w=6-e-3*m; b=4*h-m
    return [p,3*m-2*h,4-m-2*h,z,w-z,4-2*h,
        *(x-b for x in (z+5*m+2*p,z+3*m+4*p,z+2*m+4*p+f,z+m+4*p+2*f,
           w+3*m,w+m+p+f,2*z+3*m,2*z+2*m+f,z+w+2*m,3*z+3*m,
           3*z+2*m+f,2*z+w+2*m,3*m+3*p+f,2*m+4*p+f,m+4*p+2*f,
           4-2*h+3*m+3*p,4-2*h+m+4*p+f,8-3*m,10-e-3*m))]
def check_triangle():
    a=gaps(Q(1),Q(1)); b=gaps(Q(1),Q(4,3)); c=gaps(Q(4,3),Q(4,3))
    assert all(x>=0 for x in a+c) and all(x>0 for x in b)
    print("PASS triangle affine corners with strict interior off m=h",flush=True)

def main(scope):
    gen=(scope/"mf910-AK-second-late-axis/generate.py").read_text()
    gen=sub(gen,"early={}","early={v:0 for k,v in ys.items() if k not in (2,3,4,5,7)}")
    gen=sub(gen,"keep=[(e,c) for e,c in out.items() if sum(i*j for i,j in zip(e,weight))<=6]","keep=list(out.items())")
    gen=sub(gen,"full-with-Y9-Y10-second-late.pkl","angular-full.pkl")
    sj=(scope/"mf890-AK-actual-moving-angle-strip/scout.py").read_text()
    sj=sub(sj,"mf824-q-falls-low-D-fixed.pkl","angular-full.pkl")
    sj=sub(sj,"not in (2,3,5)","not in (2,3,4,5,7)")
    sj=sub(sj,"frozen={F:0,G:0,Z:0}",'f,g,z,z4,z7=symbols("earlyF earlyG earlyZ late4 late7")\nfrozen={F:a*f,G:a*g,Z:a*z,ys[4]:a**3*z4,ys[7]:a**3*z7}')
    sj=sj[:sj.index("from sympy import sympify")]+sj[sj.index("diff0="):]
    with TemporaryDirectory() as tmp:
        wd=Path(tmp)
        (wd/"g.py").write_text(gen)
        (wd/"s.py").write_text(sj)
        for f,args in ((wd/"g.py",[scope]),(scope/"mf698-q-falls-generic/high.py",[]),(wd/"s.py",[scope])):
            run([executable,f,*args],cwd=wd,check=True)

if __name__=="__main__":
    check_triangle()
    main(Path(argv[1]).resolve() if len(argv)>1 else Path(__file__).resolve().parent)
