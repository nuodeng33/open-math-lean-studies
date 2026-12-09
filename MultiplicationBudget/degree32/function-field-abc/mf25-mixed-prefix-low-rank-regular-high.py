"""New five-by-five inverse on the old low-pivot-zero chart."""
from pathlib import Path
from pickle import load,dump
from itertools import combinations
head=Path(__file__).with_name('mf25-mixed-prefix-low-rank-data.py').read_text()
exec(head[:head.index('orig=')])
d0=det([row[:5] for row in direct])
assert d0
values=[]
for k in range(5):
 A=[row[:] for row in direct]
 for row in A:row[k]=row[5]
 values.append(det([row[:5] for row in A])/d0)
assert all(sum((x*y for x,y in zip(row,values)),K.zero)==row[5] for row in direct)
p=Path(__file__).with_name('mf25-supra-mixed-pone-finite-high.py').read_text()
s=p[p.index('T,q,t,F='):p.index('def save')]
s=s.replace('v=[T.ground_new(rec(a))+F*T.ground_new(rec(b)) for a,b in RB]','v=list(map(T.ground_new,values))').replace('C[(0,0)]','C[(0,0)]')
exec(s)
from pickle import dump
def save_item(e):
 return {k:(dict(v.numer),dict(v.denom)) for k,v in e.items()}
rows={n:save_item(coeff(32-n,g)) for n,g in [(23,3),(19,3),(18,2),(17,1),(15,3)]}
old,det0,*_=load(open('/tmp/mf25-mixed-prefix-low-rank-data.pkl','rb'))
dump((old,det0,base.to_dict(),rows),(Path('/tmp')/'mf25-mixed-prefix-low-rank-regular-high.pkl').open('wb'))
print('old singular chart with new full low inverse reconstructed',flush=True)
