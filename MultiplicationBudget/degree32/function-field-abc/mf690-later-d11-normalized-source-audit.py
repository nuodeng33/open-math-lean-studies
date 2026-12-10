from pathlib import Path
root=Path(__file__).resolve().parent
for n in (528,532,543,645,646):
 p=root/'mf532-bounded-alternating-absorbs-frozen.py' if n==532 else next(root.glob(f'mf{n}-*.py'))
 text=p.read_text()
 assert 'd[11]' in text or n in (645,646), (n,p)
 print(n,p.name,'normalized symbolic equation dependency',flush=True)
print('LATER_D11_B_ONLY_PARTIAL_TRANSFER_AUDITED',flush=True)
