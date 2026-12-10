from pathlib import Path
r=Path(__file__).resolve().parent
for n in (547,552,553,618,636,637,638,639,640,641,642,643):
 p,=r.glob(f'{n}-*.md')
 assert p.stat().st_size>0
 print(n,p.name,flush=True)
# This is a source-closure check, not a substitute for the valuation argument.
print('LATER_D11_FULL_DEEP_SOURCE_CLOSURE',flush=True)
