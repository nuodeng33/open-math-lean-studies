from pathlib import Path
repo=Path(__file__).resolve().parent
code=repo/'mf627-Q22-char0-F4-tangency.py'
src=code.read_text().split('freeze={')[0].replace('p=Path(__file__).resolve().parent','p=repo')
exec(compile(src,str(code),'exec'))
drop={I:0,J:0,q:0,Rr:0,W:0}
hi1=expand(homogeneous(Gs[23],1).subs(drop))
assert hi1.coeff(V)==2
vv=-hi1.subs(V,0)/2
lq=(homogeneous(Ls[7],2)-(Z-2)*homogeneous(Ls[10],2)-(U-2)*homogeneous(Ls[9],2)).subs(drop).subs(V,vv)
hq=homogeneous(Gs[19],2).subs(drop).subs(V,vv)
diff=expand(lq-Bb*hq)
print("quad feedback pure and mixed late Y4 correction:",factor(diff),flush=True)

assert diff==0
print('MF25_Q22_LATE_F4_WEIGHTED_FEEDBACK_633_OK',flush=True)
