"""On a lost low s pivot, use other augmented minors before deciding rank."""
from pathlib import Path
from pickle import dump
z=Path(__file__).with_name('mf25-resonance-active-low-singular-Js-loss.py').read_text()
exec(z[:z.index("crt('J-loss'")]+z[z.index('def clear('):z.index("crt('s-loss'")])
X={i:tuple(clear(co(f,'s',j)) for j in (0,1)) for i,f in N.items()}
H=S0.gcd(S1)
print('joint A-augmentation curve factors',[(v.degrees(),m) for v,m in H.factor()[1]],flush=True)
for f,m in H.factor()[1]:
 print('component',f.degrees(),[(i,not z%f,not y%f) for i,(z,y) in X.items()],flush=True)
T=S0//H;U=S1//H
if T.total_degree()>0 and U.total_degree()>0:
 R=sat(T.resultant(U,'b'),W*j1)
 print('residual s-loss r support',[(x.degrees(),m,str(x) if x.total_degree()<10 else None) for x,m in R.factor()[1]],flush=True)
 dump((T.to_dict(),(W*j1).to_dict(),{0:U.to_dict()},R.to_dict()),open('/tmp/mf25-resonance-active-low-singular-s-loss-residual.pkl','wb'))
dump((names,W.to_dict(),j1.to_dict(),j0.to_dict(),H.to_dict(),{i:(z.to_dict(),y.to_dict()) for i,(z,y) in X.items()}),open('/tmp/mf25-resonance-active-low-singular-s-loss-components.pkl','wb'))
