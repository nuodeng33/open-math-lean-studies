import sys
from pathlib import Path
from sympy import symbols,Poly,expand,resultant
rdir=Path(sys.argv[1])
src=(rdir/'outer-beta3-exact-high-weights.py').read_text()
exec(src[:src.index('for n,expr in H.items():')])
a,h,p,l,k,r,v,i,J,b=symbols('a h p l k r v i J b')
N=[17,18,23,19,15]
HH={n:Poly(H[n].subs(d[5],D7exact),q,t) for n in N}
for n in N:
 assert all(j<=1 and (j==0 or i0==0) for i0,j in HH[n].monoms())
def table(reg):
 data={2:(a,0,0,1),3:(h,0,1,0),4:(p,0,0,0),6:(l,0,0,1),7:(k,0,1,0),
       8:(r,0,0,0),10:(i,0,0,1),11:(J,3,0,0),12:(b,0,0,0)}
 data[9]=(v,0,1,1) if reg=='gt' else (v,0,3,0)
 vals={d[j]:v0 for j,v0 in data.items()}
 vals.update({Y[j]:(symbols(f'Y{j}'),j,0,0) for j in range(2,13)})
 if reg=='gt':
  verts=[(0,0),(1,2),(3,2),(3,0)]
  cuts={17:(1,0),18:(0,1),23:(1,1),19:(1,1),15:(1,1)}
 elif reg=='lt':
  verts=[(0,0),(0,2),(1,2)]
  cuts={17:(1,0),18:(2,0)}
 else:
  verts=[(0,0),(1,2)]
  cuts={17:(1,0),18:(2,0),23:(3,0),19:(3,0),15:(3,0)}
 out={}
 for n,(u,w) in cuts.items():
  for key,cc in HH[n].terms():
   ans=0
   for idx,c in Poly(cc,*vals).terms():
    c0,s0,e0=[sum(t[i0+1]*k0 for t,k0 in zip(vals.values(),idx)) for i0 in range(3)]
    T=[c0+(s0-u)*ss+(e0-w)*ee for ss,ee in verts]
    assert min(T)>=0,(reg,n,key,idx,T)
    if max(T)==0:
     for t,k0 in zip(vals.values(),idx):c*=t[0]**k0
     ans+=c
   out[n,key]=expand(ans)
 return out
Q,Q3,T=(1,0),(3,0),(0,1)
lp=table('lt')
assert lp[18,Q3]==0 and lp[18,T]==3*h*h
assert lp[17,Q3]==-64*h and lp[17,T]==3*(2*p*h+k)
print('506 strict 2sigma<e: exact leading H18 and H17 exclude tied/t-dominant',flush=True)
eq=table('eq')
assert eq[17,Q3]==-64*h and eq[17,T]==3*(2*p*h+k)
assert eq[18,Q3]==-64*a and eq[18,T]==3*(2*a*p+l+h*h)
assert eq[23,Q]==-80*a*h
assert expand(eq[19,Q].subs({a:0,l:-h*h},simultaneous=True)-2*(v-15*h**3))==0
sub={a:0,l:-h*h,v:15*h**3}
assert eq[15,Q3].subs(sub,simultaneous=True)==0
assert expand(eq[15,T].subs(sub,simultaneous=True)-40*h**3)==0
print('506 collision 2sigma=e: exact 40h^3 contradiction for q-pole tie',flush=True)
g=table('gt')
assert g[17,Q3]==-64*h and g[17,T]==3*(2*p*h+k)
assert g[18,Q3]==-64*a and g[18,T]==3*(2*a*p+l)
assert g[23,Q]==-80*a*h
assert expand(g[19,Q].subs({p:0,a:0,i:0,h:0,b:0},simultaneous=True)-2*v)==0
print('506 strict 2sigma>e: tied q poles force a=l=0, and strict q ridge H19 slope 2v',flush=True)
print('506 MF25_BOTH_EARLY_GEOMETRIC_POLE_COEFFICIENTS_VERIFIED',flush=True)
