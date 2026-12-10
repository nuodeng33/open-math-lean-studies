#!/usr/bin/env python3
"""Exact early-freeze angular identity controlling the tilted low feedback."""
from pathlib import Path
p=Path(__file__).resolve().parent
src=p/'mf579-simultaneous-quad-branch-membership.py'
s=src.read_text()
exec(compile(s[:s.index('\nCO=')],str(src),"exec"))
drop={I:0,J:0,q:0,Rr:0,W:0}
hi1=expand(homogeneous(Gs[23],1).subs(drop))
assert hi1.coeff(V)==2
v1=-hi1.subs(V,0)/2
lq=expand((homogeneous(Ls[7],2)-(Z-2)*homogeneous(Ls[10],2)-(U-2)*homogeneous(Ls[9],2)).subs(drop).subs(V,v1))
hq=expand(homogeneous(Gs[19],2).subs(drop).subs(V,v1))
diff=expand(lq-Bb*hq)
assert diff==0,diff
print("exact quadratic identity R7-(F3-2)R10-(F2-2)R9 = b H19 after H23 linear projection")
print("MF25_SIMULTANEOUS_QUADRATIC_TILT_IDENTITY_619_OK")
