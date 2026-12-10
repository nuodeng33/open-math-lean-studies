"""Rebuild the precise jets for the A-secondary (m,h)=(1,4/3) check.

Theorem (only the original strict §868 A-secondary front).
No branch satisfies |m-1| <= 1/1000 and |h-4/3| <= 1/1000,
while retaining every other original guard. In particular m=1,
h=4/3 and part of the m>1 side are now excluded.

Write delta=h-m, e=h-m/2, beta=3m+4delta and f0=2-e. The
regular target C/a^3 at the closed moving angle starts with
-73*U*a^3*p^4/12. In addition to §912, the jets here give zero
closed coefficients a^2*p*z_i*z_j, a^2*p^4*z_i, and a*p^7*z_i
for first-late normalized z_i=F_i/a^3, i in {4,7}.
The quadratic readout uses z_i=a*p^2*j_i, where the tested
term becomes a^4*p^5 quadratic in independent stars. For
linears take z_i=a^2*p^2*j_i, reading a^4*p^6 and a^3*p^9.
All computations assert the full nine residual rows are zero.
The low-expression p cutoffs exceed the tested output orders
by the maximum two powers divided from any normalized row.

These moving-angle coefficients agree with the targeted fixed
early angle ones. With quadratic surrogates, the angular change
begins in (a^2), the closed early C derivative is in (a^3), and
the old linear derivative (a^5*p^2,a*p^4)*z times angle change
first contributes a^4*p^6 or a^8*p^4. Neither reaches a^4*p^5.
With the linear surrogates, the angle change begins in (a^3),
so neither the early derivative nor late-star terms contribute
to the readouts in a-degree at most 4.

Consequently first-late linear errors lie in
(a^5*p^2,a^5*p^3,a^3*p^4,a^2*p^5,ap^8,ap^4*E)*z.
First-pair quadratic errors lie in a^2(a,p^2,E)*z_i*z_j.
Other inequalities and lower bounds on actual sources come
from §§909–912: v(z)>=4-3m, v(other z)>=6-e-3m,
v(E)>=f0, true angle displacement >=4-2h. The affine corner
checks below compare every surviving term with beta (or the
raw target order beta+3m); their minimum gap is 967/6000.
The inequalities hold throughout the rectangle by affinity.
Thus the same nonzero closed coefficient survives in the true
target, contradicting its defining zero. No other original
chart or global B-parity conclusion follows.
"""
from fractions import Fraction as Q
from pathlib import Path
from subprocess import run
from sys import executable, argv
from tempfile import TemporaryDirectory

def once(s,a,b):
    assert s.count(a)==1,a
    return s.replace(a,b)

def check_window():
    eps=Q(1,1000)
    minimum=None
    for m in [1-eps,1+eps]:
        for h in [Q(4,3)-eps,Q(4,3)+eps]:
            p=h-m; e=h-m/2; b=3*m+4*p; f=2-e
            z=4-3*m; w=6-e-3*m
            gaps=[
                m,h-m,3*m-2*h,4-m-2*h,z,w-z,4-2*h,
                *(x-b for x in (z+5*m+2*p,z+3*m+4*p,z+2*m+5*p,z+m+8*p,z+m+4*p+f)),
                *(x-b for x in (w+2*m+p,w+m+4*p,w+m+p+f)),
                *(x-b for x in (2*z+3*m,2*z+2*m+2*p,2*z+2*m+f,z+w+2*m,3*z+2*m)),
                *(x-b for x in (3*m+3*p+f,2*m+4*p+f,m+9*p+f,m+4*p+2*f)),
                *(4-2*h+x-b for x in (3*m+3*p,m+4*p+f)),
                *(x-(b+3*m) for x in (Q(8),10-e)),
            ]
            assert all(c>0 for c in gaps)
            bound=min(gaps)
            minimum=bound if minimum is None else min(bound,minimum)
    assert minimum==Q(967,6000)
    print("minimum strict gap",minimum,flush=True)

def main(scope):
    check_window()
    ref=scope/"mf909-AK-next-late-order"
    basegen=(ref/"generate.py").read_text()
    basesolve=(ref/"scout.py").read_text()
    assert basesolve.count("\nassert value(polys[8],vals)==")==1
    basesolve=basesolve.split("\nassert value(polys[8],vals)==")[0]+"\n"
    basesolve=once(basesolve,"F:a**2*ef,G:a**2*eg,Z:a**2*ez","F:0,G:0,Z:0")
    for name,a,p,weight in (("second",4,5,7),("first_a4",4,6,8),("first_p9",3,9,11)):
        gen=once(basegen,"<=9]",f"<={weight}]")
        solve=once(basesolve,"na,np=3,7",f"na,np={a},{p}")
        if name=="second":
            for j in ("j4","j7"):
                solve=once(solve,f"a**5*p0**2*{j}",f"a**4*p0**2*{j}")
        with TemporaryDirectory() as wd:
            wd=Path(wd)
            (wd/"gen.py").write_text(gen)
            (wd/"solve.py").write_text(solve)
            for script,args in ((wd/"gen.py",[scope]),
                (scope/"mf698-q-falls-generic"/"high.py",[])):
                run([executable,script,*args],cwd=wd,check=True,capture_output=True)
            out=run([executable,wd/"solve.py",scope],cwd=wd,check=True,
                    capture_output=True,text=True)
            row=out.stdout.strip().splitlines()[-1]
            assert row.startswith("MF888_RECENTERED_C_TABLE ")
            assert "(3, 4): -73*U/12" in row and "late4" not in row and "late7" not in row, row
            print(name,row,flush=True)

if __name__=="__main__":
    main(Path(argv[1]).resolve() if len(argv)>1 else Path(__file__).resolve().parent)
