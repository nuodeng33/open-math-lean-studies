"""Evaluate frozen coefficient on the two exact common projected curves."""
from pathlib import Path
from pickle import dump
z=Path(__file__).with_name('mf25-resonance-active-Wzero-same-q.py').read_text()
exec(z[:z.index('L=[]')])
L=[]
for X,m in F.factor()[1]:
 if X.degrees()[2]==0:continue
 row=H[18] if c(H[18],0,1)%X else H[15]
 b1,b0=c(row,0,1)%X,c(row,0,0)%X
 if not b1:
  print('b undetermined',X.degrees(),flush=True);continue
 def bs(f):
  d=f.degrees()[0]
  if d<0:return f
  r=K.constant(0)
  for j in range(d+1):
   r=(r+c(f,0,j)*b1**(d-j)*(-b0)**j)%X
  return r
 row=bs(S[18])
 if not c(row,4,1)%X:row=bs(S[15])
 q1,q0=c(row,4,1)%X,c(row,4,0)%X
 if not q1:
  print('q undetermined',X.degrees(),flush=True);continue
 def qs(f):
  d=f.degrees()[4]
  if d<0:return f
  r=K.constant(0)
  for j in range(d+1):
   r=(r+c(f,4,j)*q1**(d-j)*(-q0)**j)%X
  return r
 R=qs(bs(Y['freeze']))
 z0,z1=c(R,6,0),c(R,6,1)
 print('projected curve and freeze constant/tau degrees',X.degrees(),z0.degrees(),z1.degrees(),flush=True)
 L.append((X.to_dict(),b0.to_dict(),b1.to_dict(),q0.to_dict(),q1.to_dict(),z0.to_dict(),z1.to_dict()))
dump((names,L),open(f'/tmp/mf25-resonance-active-Wzero-curve-freeze-{free}.pkl','wb'))
