"""Modular diagnostic with t cleared before q, and rho active."""
from pathlib import Path
H=Path(__file__).with_name('mf25-resonance-regular-qt.py').read_text()
exec(H[:H.index("a=pcoef(Y[23]")])
rho=Q.gens()[3]
guard*=rho
Y={i:sat(x,guard) for i,x in Y.items()}
t1=pcoef(Y[17],'t',1);t0=pcoef(Y[17],'t',0)
assert t1
Z={}
for i,x in Y.items():
 if i==17:continue
 Z[i]=sat(put(x,'t',t0,t1),guard)
 print('t removed',i,Z[i].degrees(),len(Z[i].to_dict()),flush=True)
a=pcoef(Z[23],'q',1);b=pcoef(Z[23],'q',0)
assert a
H=guard*a
P={}
for n,x in Z.items():
 if n==23:continue
 Z0=put(x,'q',b,a)
 print('q cleared untrimmed',n,Z0.degrees(),len(Z0.to_dict()),flush=True)
 P[n]=sat(Z0,H)
 print('q cleared guarded',n,P[n].degrees(),len(P[n].to_dict()),flush=True)
T=sat(put(t1,'q',b,a),H)
dump((tuple(names[:4]),{j:v.to_dict() for j,v in P.items()},(H*T).to_dict()),
 open(f'/tmp/mf25-resonance-qt-tfirst-{p}.pkl','wb'))
