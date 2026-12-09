"""p0/r-unit early even with faster t: exact near-leading constraints."""
from pathlib import Path
src=Path(__file__).with_name('outer-beta3-early-even-active.py').read_text()
exec(src[:src.index('data={')])
h,k,u,v,U,J0,F=map(V.get,('h','k','u','v','U','J0','F'))
# Affine weights m+n*e. d4,d8,d12 can have any integral higher terms:
# no leading equation discarded by setting their residues to 0 or r.
data={2:(a,0,1),3:(h,3,0),4:(p,0,0),6:(l,0,1),7:(k,3,0),
      8:(r,0,0),9:(v,3,1),10:(i,0,1),11:(J0,3,0),12:(b,0,0)}
conv={d[j]:value for j,value in data.items()}
conv.update({Y[j]:(U if j==3 else symbols(f'Y{j}'),j,0) for j in range(2,13)})
out={}
for n,(wm,wn) in [(17,(3,0)),(15,(3,1)),(23,(3,1)),(19,(3,1))]:
    P=Poly(H[n].subs(d[5],D7exact),q,t)
    for mon,Cij in P.terms():
        L=0
        for powers,c in Poly(Cij,*conv).terms():
            if not c: continue
            m=sum(conv[z][1]*ee for z,ee in zip(conv,powers))
            nn=sum(conv[z][2]*ee for z,ee in zip(conv,powers))
            assert m>=wm and m+2*nn>=wm+2*wn, (n,mon,powers)
            if (m,nn)==(wm,wn):
                for z,ee in zip(conv,powers): c*=conv[z][0]**ee
                L+=c
        out[n,mon]=expand(L)
S={p:0,b:0,l:0,i:a*r/3}
assert expand(out[17,(0,1)].subs(S)-3*k)==0
S[k]=0
assert expand(out[15,(0,1)].subs(S)-3*v)==0
S[v]=0
assert expand(out[23,(1,0)].subs(S)+10*a*(8*h-3*U))==0
assert out[23,(0,0)].subs(S)==0
S.update({A:0,F:0,u:a*(U-2*h)})
assert expand(expr(lo[5]).subs(S)-r*r*(h*r-3*J0))==0
assert expand(expr(lo['prefix']).subs(S))==0
assert expand(expr(lo[11]).subs(S)-16*a*r*(-J0-U*r+3*h*r)/3)==0
assert expand(expr(lo[3]).subs(S)-a*r*r*(5*J0-13*U*r+33*h*r)/3)==0
print('Faster t pins k=v=0; H23 initial polynomial is -10*a*(8*h-3*U)*q.')
assert expand(out[23,(1,0)].subs(S).subs({h:3*J0/r,U:8*J0/r}))==0
print('Low R5 gives r*h=3*J0; low R11 and R3 give r*U=8*J0. H23 slope cancels at this profile.')
