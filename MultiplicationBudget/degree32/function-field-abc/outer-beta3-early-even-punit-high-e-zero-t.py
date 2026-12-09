"""All high-e bounded zero-t residues are empty on the odd p-unit chart."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-punit-high-e-integral-q.py').read_text())

# The actual order-five constants, retaining the centered frozen base.
for mon,w in [(q*q,-10),(q,10)]:
    assert expand(frozen_high(15,mon)-w*d[4]**(3-Poly(mon,q).degree())*delta0)==0

# At t=0 and q nonzero the high rows eliminate i,J,V by the indicated pivots,
# without selecting any low pivot or dividing by a.
Aq=-2*(32*q**3-60*q**2-3*q*r+36*q-5)
Bq=-20*q*q+36*q-15
evq=E18.subs(t,0)
high17=diff[17].subs(t,0)
high23=diff[23]+q
high19=diff[19]+2*q-Q(3,2)
high15=H15d.subs(t,0)+4*q**3-10*q*q+10*q-Q(7,2)
assert expand(high17-(Aq*Hh+Bq*Kh-2*q*Jh))==0
iq=solve(evq,i)[0]
Jq=solve(high17,Jh)[0]
Vq=solve(high23,Vh)[0]
Esubs={i:iq,Jh:Jq,Vh:Vq}
Z19=expand(high19.subs(Esubs,simultaneous=True))
Z15=expand(high15.subs(Esubs,simultaneous=True))
assert cancel(Z15+4*(q-1)*Z19+Q(5,2)*(q-1)*(2*q-1)*(80*a*Hh-1))==0
assert expand(Z19.subs({a:1,Hh:Q(1,80)})+6*(l+2)*(Kh+Q(1,40)))==0
print('267: exact high compatibility forces 80*a*H=1 outside the two q resonances.')

j0,k0=symbols('jj0 kk0')
for fixed,vec,vs in [
    ({a:1},Matrix([Q(1,80),-Q(1,40),j0,(3*l-24)/80]),(j0,i,b,l,r)),
    ({a:1,l:-2},Matrix([Q(1,80),k0,j0,3*k0-Q(3,10)]),(j0,k0,i,b,r))]:
    assert gb1([z.subs(fixed) for z in [e6,e10,*list(Hmix*vec+src)]],vs)
print('267: both nonresonant directions fail the inhomogeneous low system.')

# For each resonance retain both even projective charts; the high rows
# leave H,K as the only unpinned odd coordinates, so the low solution
# and H19 are tested simultaneously.
lowdiff=Hmix*Matrix([Hh,Kh,Jh,Vh])+src
for q0 in [1,Q(1,2)]:
    es={z:val.subs(q,q0) for z,val in Esubs.items()}
    polys=[expand(z.subs(q,q0).subs(es,simultaneous=True)) for z in [e6,e10,high19,*list(lowdiff)]]
    assert gb1([z.subs({a:0,l:1}) for z in polys],(Hh,Kh,b,r))
    assert gb1([z.subs(a,1) for z in polys],(Hh,Kh,b,l,r))
print('267: q=1 and q=1/2 at zero t are excluded in both even projective charts.')
