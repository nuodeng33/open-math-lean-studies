"""Finite overlap when both the l inverse and completed prefix inverse fail."""
from pathlib import Path
from pickle import load,dump
from flint import ctx,fmpq_mpoly_ctx
ctx.threads=1
root=Path('/tmp')
a,b,cols,g=load((root/'mf25-mixed-prefix-low-rank-data.pkl').open('rb'))
B=fmpq_mpoly_ctx.get(('b','r'))
A,C,G=map(B.from_dict,(a,b,g))
U=A.resultant(C,'b')
print('singular overlap norm degree/factors',U.degrees(),[(f.degrees(),m,str(f) if f.total_degree()<10 else None) for f,m in U.factor()[1]],flush=True)
Z={0:C.to_dict(),**{i+1:M for i,M in enumerate(cols)}}
dump((A.to_dict(),G.to_dict(),Z,U.to_dict()),(root/'mf25-mixed-prefix-low-rank-overlap.pkl').open('wb'))
