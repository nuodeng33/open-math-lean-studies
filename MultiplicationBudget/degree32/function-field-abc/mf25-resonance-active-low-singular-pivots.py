"""Prepare exceptional low determinant branch of the one-parameter resonance."""
from pathlib import Path
z=Path(__file__).with_name('mf25-resonance-one-parameter-active.py').read_text()
exec(z[:z.index("print('s-free low determinant")])
def co(H,name,n):
 j=names.index(name)
 return K.from_dict({v[:j]+(0,)+v[j+1:]:a for v,a in H.to_dict().items() if v[j]==n})
dd=sat(D,W)
w=dd.factor()[1]
print('D remaining factors',[(v.degrees(),i) for v,i in w],flush=True)
for H,e in w:
 print('component',H.degrees(),e,flush=True)
 for n,F in N.items():
  c0=co(F,'s',0)%H;c1=co(F,'s',1)%H
  print(n,c0.degrees(),c1.degrees(),flush=True)
  if c1 and H.degrees()[2]==1:
   j1,j0=co(H,'J0',1),co(H,'J0',0)
   def clear(T):
    d=T.degrees()[2]
    if d<0:return T
    return sat(sum((co(T,'J0',j)*j1**(d-j)*(-j0)**j for j in range(d+1)),K.constant(0)),W*j1)
   s0,s1=clear(c0),clear(c1)
   print('pivot permitting J0 and s elimination',j1.degrees(),s1.degrees(),flush=True)
   print('result of pairwise low affine compatibility on this pivot',[(c1*co(V,'s',0)-c0*co(V,'s',1)).__mod__(H).degrees() for V in N.values()],flush=True)
   dump((names,W.to_dict(),H.to_dict(),{k:X.to_dict() for k,X in N.items()},j1.to_dict(),s1.to_dict()),open('/tmp/mf25-resonance-active-low-singular-pivots.pkl','wb'))
   break
