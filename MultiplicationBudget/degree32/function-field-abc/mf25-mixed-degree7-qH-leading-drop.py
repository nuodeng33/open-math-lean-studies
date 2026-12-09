"""Classify q=q_H at zeros of leading b coefficient without using it as a pivot."""
from pathlib import Path
from itertools import combinations
from pickle import dump
exec(Path(__file__).with_name('mf25-mixed-degree7-finite-norm.py').read_text().split('Z={')[0])
def sub0(f,m):
 return sum((base(c(f,2,k))*(-h0)**k*h1**(m-k) for k in range(f.degrees()[2]+1)), B.constant(0))
D={n:[sub0(c(G[n],4,j),G[n].degrees()[2]) for j in (0,1)] for n in (15,18,19)}
R=B.from_dict({(0,k[1]):x for k,x in P.to_dict().items() if k[0]==7})
Z0={(i,j):((D[i][0]*D[j][1]-D[i][1]*D[j][0])%P).to_dict() for i,j in combinations(D,2)}
dump((P.to_dict(),g.to_dict(),Z0,R.to_dict()),(root/'mf25-mixed-degree7-qH-leading-drop.pkl').open('wb'))
s=Path(__file__).with_name('mf25-mixed-degree7-exact-fibers-primitive.py').read_text().replace("degree7-finite-pseudonorm-0.pkl","degree7-qH-leading-drop.pkl").replace("if len(h)!=8:","if len(h)<=1:").replace("degree7-exact-fibers'+","degree7-qH-leading-drop-fibers'+")
exec(s)
