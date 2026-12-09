from pathlib import Path
from pickle import load,dump
name=Path(__file__).with_name('mf25-critical-pone-finite-high.py')
s=name.read_text()
OLD,NEW,W,VA=load(open('/tmp/mf25-critical-bounded-low-singular-inverse.pkl','rb'))
s=s[:s.index('pivot=R[17]')]
s=s.replace("RB,RF=load(open('/tmp/mf25-cubic-frozen-critical-low-p1.pkl','rb'))","")
s=s.replace('v=[T.ground_new(rec(a))+F*T.ground_new(rec(b)) for a,b in RB]','v=list(map(lambda z:T.ground_new(rec(z)),VA[:5])); F=T.ground_new(rec(VA[5]))')
s=s.replace("dump({n:save(w) for n,w in R.items()},open('/tmp/mf25-critical-pone-finite-high.pkl','wb'))","dump((OLD,NEW,W,{n:save(w) for n,w in R.items()}),open('/tmp/mf25-critical-bounded-new6-high.pkl','wb'))")
exec(s)
