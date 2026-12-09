# 142. Exclude odd poles on the exceptional (4,2,-3,0) Newton ray

The ray has v(b),v(r),v(J),v(q)=(-4n,-2n,3n,0) for n>0.
Use the original rational functions h=Jr, B=b/r²,
U=1/(J²r³), so r=U^-1 h^-2, J=U h³, b=B U^-2 h^-4.
The high rows force the residue B=-1/6. With monomial factors
cleared, denote the resulting polynomials by primes. W',P',
Q',s0' have h-weights -12,-26,-28,-32 (unit U powers
irrelevant), so tau has prefactor h^-2.

The B derivative of H19' at h=0,B=-1/6 is a unit multiple
of q. Holding the actual U,q fixed, Hensel/first-order
division gives v(B+1/6)>=v(h). Both P',Q' vanish on
that leading B locus, so v(P'),v(Q')>=v(h). If s0' is
a unit there can be no pole. Otherwise its leading specialization
forces U=-592/189 because q is a unit.

At that center form exact H18 reduced by canceling its whole
h=0 row against H19 with polynomial multipliers, then divide
by h. The normal Jacobian in B,U of (H19,H18 reduced) is
a nonzero scalar times q³. It defines a unique formal graph
over h with the actual q held as unit parameter. Separately
the normalized s0 and old guard T have a nonzero B,U normal
Jacobian, since the leading T contains (6B+1)(27U+64)B
and the leading specialized s0 at B=-1/6 is unit multiple
of q(189U+592). Their formal graph's s0 q slope has first
h coefficient -91209567721551298560/(7q), nonzero for every
allowed residue unit q. In particular the slope is not
identically zero on that graph. Exact elimination of q from
the normalized s0 verifies that the cleared value of each
normalized high row is divisible by the normalized T. Thus
on the formal (s0,T) graph the high rows vanish, because the
q slope is not identically zero. The reduced high18 also
vanishes there. By Hensel uniqueness this is the same graph
as for the actual high equations near the center. It forces
s0 identically zero, not a genuine source branch. The finite
jets are used only to certify the nonzero first coefficient
of the pivot, not as evidence of an all-orders identity.

This treats this ray alone; its adjacent full normal cones,
other simultaneous weights and global parity remain open.
