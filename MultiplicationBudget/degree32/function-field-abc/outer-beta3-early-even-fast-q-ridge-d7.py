"""Next H17/low input residue on the strong-q faster-q ridge."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-q-large-pole-ridge.py').read_text())
uT=Poly(expand((T17-3*(d[7]-d[4]*Y[3]/4)).xreplace(change)),m)
def fm(expr,want0,want1,strict):
    # The coefficient is independent of d6 and d9 or any slots
    # whose order is only e. The weights below use f for d2.
    assert not expr.has(d[6],d[9],d[10],d[11],d[12],m)
    for u,v in monomials(expr):
        G0=u-want0
        G1=u+Q(2,3)*v-(want0+Q(2,3)*want1)
        assert min(G0,G1)>=0
        if strict: assert max(G0,G1)>0
fm(uT.nth(0)+Q(3,8)*d[2]**2*Y[3],3,2,True)
for kk in range(1,uT.degree()+1):
    fm(uT.nth(kk),0,0,False)
assert Q(8,10)/Q(64,25)==Q(5,16)
assert (Q(5,16)+Q(3,8))/3==Q(11,48)
K7,K9=symbols('K7 K9')
raw=expand(B1.xreplace(change).subs({d[7]:d[4]*Y[3]/4+K7,d[9]:d[6]*Y[3]/8+K9}))
assert raw.coeff(K7)==-6*d[2]+2*Y[2] and raw.coeff(K9)==2
V=Poly(raw.subs({K7:0,K9:0}),m)
# In the next checks use f for d2 and e=4f-2 for d6.
def onr(expr,j):
    assert not expr.has(d[8],d[9],d[10],d[11],d[12],m)
    for ex,c0 in Poly(expr,*weights).terms():
        if not c0: continue
        rates=[]
        for f0 in (Q(1,2),Q(2,3)):
            e0=4*f0-2
            v0=sum((a+(e0 if z==d[6] else f0)*b)*n for (z,(a,b)),n in zip(weights.items(),ex))
            rates.append(v0+j*(5-f0)-(3+3*f0))
        assert min(rates)>=0 and max(rates)>0, (rates,expr)
onr(V.nth(0)-Q(9,2)*d[2]**3*Y[3],0)
onr(V.nth(1)+Q(3,4)*d[6],1)
for jj in range(2,V.degree()+1):
    onr(V.nth(jj),jj)
assert Q(64,30)/Q(64,25)==Q(5,6)
assert -(Q(9,2)-6*Q(11,48)-Q(3,4)*Q(5,6))/2==-Q(5,4)
print('230: strong-q ridge fixes the next d7 and d9 corrections with residues 11/48 and -5/4.')
