from pathlib import Path
s=Path(__file__).with_name('mf25-mixed-degree7-exact-fibers-primitive.py').read_text().replace("degree7-finite-pseudonorm-0.pkl","prefix-low-rank-regular-project.pkl").replace("if len(h)!=8:","if len(h)<=1:").replace("degree7-exact-fibers'+","prefix-low-rank-regular-fibers'+").replace("Z=fmpq_mpoly_ctx.get(('b','r'))","Z=fmpq_mpoly_ctx.get(('b','r','q','t','F'))").replace('for (i,j),a in f.to_dict().items()','for (i,j,*_),a in f.to_dict().items()').replace('for (i,j),a in D.items()','for (i,j,*_),a in D.items()')
exec(s)
