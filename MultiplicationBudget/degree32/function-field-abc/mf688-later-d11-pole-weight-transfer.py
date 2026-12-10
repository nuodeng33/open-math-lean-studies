from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.argv[1:]=[str(here)]
f=(here/'mf506-early-both-weights.py').read_text().split("Q,Q3,T=(1,0)",1)[0]
old={}
exec(f,old)
assert not old["D7exact"].has(old["d"][11])
new={}
f1=f.replace('11:(J,3,0,0)','11:(J,0,1,0)')
assert f1!=f
exec(f1,new)
for tag in ('lt','eq','gt'):
 a=old['table'](tag)
 b=new['table'](tag)
 J=new['J']
 assert set(a)==set(b)
 for u in a:assert a[u]==b[u].subs(J,0).expand(),(tag,u,a[u],b[u])
 print('exact high weight extension',tag,len(a),'entries',flush=True)
print('LATER_D11_PRELIMINARY_POLE_WEIGHT_TRANSFER',flush=True)
