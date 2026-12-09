from pathlib import Path
s=Path(__file__).with_name('mf25-mixed-degree7-exact-fibers-primitive.py').read_text()
exec(s.replace('mf25-mixed-degree7-finite-pseudonorm-0.pkl','mf25-critical-bounded-low-singular-overlap.pkl').replace('if len(h)!=8:','if len(h)<=1:').replace('mf25-mixed-degree7-exact-fibers','mf25-critical-bounded-low-singular-overlap-fibers'))
