"""Exact regular q-chart residue gcd by certified CRT."""
from pathlib import Path
s=Path(__file__).with_name('mf25-mixed-degree7-crt-fibers.py').read_text().replace("degree7-finite-pseudonorm-0.pkl","degree7-regular-qscreen-0.pkl").replace("Z=fmpq_mpoly_ctx.get(('b','r'))","Z=fmpq_mpoly_ctx.get(('b','r','q'))").replace("for (i,j),a in D.items()", "for (i,j,k),a in D.items()").replace("degree7-crt-fibers'", "degree7-regular-crt'")
exec(s)
