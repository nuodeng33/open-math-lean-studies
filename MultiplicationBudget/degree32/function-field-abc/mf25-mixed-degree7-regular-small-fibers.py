"""Exact b-fiber support by r degree for the nonzero-H chart."""
from sys import argv
from pathlib import Path
s=Path(__file__).with_name('mf25-mixed-degree7-exact-fibers-primitive.py').read_text().replace("degree7-finite-pseudonorm-0.pkl","degree7-regular-qscreen-0.pkl").replace("Z=fmpq_mpoly_ctx.get(('b','r'))","Z=fmpq_mpoly_ctx.get(('b','r','q'))").replace("for (i,j),a in f.to_dict().items()", "for (i,j,k),a in f.to_dict().items()").replace("for (i,j),a in D.items()", "for (i,j,k),a in D.items()").replace("degree7-exact-fibers'+","degree7-exact-regular-fibers'+")
s=s.replace("if len(h)!=8:", "if len(h)<=1:")
exec(s)
