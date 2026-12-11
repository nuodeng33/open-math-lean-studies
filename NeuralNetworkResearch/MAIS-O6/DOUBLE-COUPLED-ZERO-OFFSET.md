# A zero auxiliary offset and the reflected opposite pair

Consider a both-sided order-five, width-nine \((4,4,1)\) exact fit with both scalar quotients of support two. Use the [output intersection and quotient structure](DOUBLE-COUPLED-FULL-HARMONIC-RANK.md#intersection-and-quotient-support). In each orbit the supported principal pair is homogeneous and clean after projection, and the two auxiliary readouts are a basis of \(I\). Their independence follows from the mixed trace relation, whose coefficients at the two principal slots are nonzero.

## The doubled code of one auxiliary

Use unit complex codes for real harmonics and common right-rotated coordinates within one orbit. Write the principal ratio as \(r>0\), the bilateral auxiliary left code as \(a\), with \(|a|=1\), and its signed right ratio as \(s\ne0\). After the principal mixed trace subtraction, its contribution to the doubled code on its readout line is
\[
\Psi_r(s,a)=(L,R)=
\left(a^2-\frac{s}{r},\ s^2a^2-sr\right).
\]
To see this, the two normalized principal slots have left doubled codes \(1,-1\) and right doubled codes \(r^2,-r^2\). Their readout difference is minus the sum of the auxiliary readouts weighted by the ratios \(s/r\), by the mixed trace equation. This gives the displayed subtraction, with the same Fourier factor \(1/2\) on both sides. A one-sided auxiliary has a nonzero doubled code on its nonzero input side, with no principal trace subtraction. For a bilateral row, either both entries of \(\Psi_r\) are nonzero or the shape is a principal slot and both are zero. In the nonzero case,
\[
R=-sr\,a^2\overline L,\qquad
\frac{|R|}{|L|}=|sr|.
\tag{1}
\]

## Transporting a scaled reflection across the aliases

Suppose that the \(B\) fundamental, in paired left and right harmonic coordinates, is supported on the graph of an invertible scaled reflection. This holds in particular when the two \(B\) auxiliary shapes form a reflected pair, regardless of their offsets. In those coordinates the graph is \(v_R=\gamma\overline{v_L}\) for one fixed nonzero complex scalar \(\gamma\).

To track the phase, write the physical Fourier codes as \(\widetilde v_L=e^{\mathrm i\beta_L}v_L\) and \(\widetilde v_R=e^{\mathrm i\beta_R}v_R\). The physical relation is then
\[
\widetilde v_R=e^{\mathrm i(\beta_R+\beta_L)}\gamma\,
                   \overline{\widetilde v_L}.
\]
At order five the alias between doubled and fundamental frequencies either keeps both codes or conjugates both codes, according to the orbit. A simultaneous conjugation conjugates the reflection coefficient and preserves the reflection relation. Exact cancellation multiplies both sides by the same real factor. Finally, if the principal frame phases of \(A\) are \(\alpha_L,\alpha_R\), its physical doubled codes corresponding to \((L_i,R_i)\) are proportional to \((e^{2\mathrm i\alpha_L}L_i,e^{2\mathrm i\alpha_R}R_i)\), with the same real factor. Hence exactness gives
\[
R_i=\Gamma\overline{L_i}
\tag{2}
\]
with one fixed \(\Gamma\ne0\) on the two independent \(A\) auxiliary readout lines. The change to the doubled local frames contributes only the common phase \(e^{-2\mathrm i(\alpha_L+\alpha_R)}\) to \(\Gamma\).

A one-sided \(A\) auxiliary cannot satisfy (2). If neither \(A\) auxiliary is a principal slot, (1) and (2) give \(s_1a_1^2=s_2a_2^2\). The signed ratios have equal magnitude. Equal signed ratios force equal projective axes and proportional harmonic forms. Opposite signed ratios force orthogonal axes, so the auxiliary mean plane is itself the graph of a scaled reflection. Its difference from the principal scaled reflection is a nonzero symmetric trace-free matrix and is invertible. Hence the two mean planes are complementary and the harmonic rank is four. Equality of the two reflection maps would instead put both auxiliary shapes on principal slots. In particular a rank-three block with neither a principal landing nor a repeated harmonic pair cannot face the reflected \(B\) configuration.

## Consequence for a zero offset

Suppose that \(A\) has harmonic rank three, no principal landing and no repeated harmonic pair. If one \(A\) auxiliary offset is zero, the \(A\) fundamental has rank one, since the other offset must be nonzero to cancel the \(B\) doubles. Thus the \(B\) doubles have rank one. A unilateral \(B\) auxiliary would give a one-sided nonzero doubled contribution. The other auxiliary is bilateral by mixed rank three, so its doubled contribution could be proportional only if it vanished. That would put the bilateral auxiliary on a principal slot and leave no third mixed direction. Thus the \(B\) auxiliaries are bilateral.

If one \(B\) doubled code vanishes, \(B\) has a principal landing and the [principal-landing theorem](DOUBLE-COUPLED-PRINCIPAL-LANDING.md) gives \(\lambda\ge103/2\). Otherwise their doubled codes are nonzero and proportional. By (1) their signed ratios have equal magnitude.

- With equal signed ratios \(s\), divide the right-code equation by \(s^2\) and compare it with the left-code equation. If \(s^2\ne r^2\), the proportionality factor is one and the unit doubled axes coincide. At \(s^2=r^2\), the left-code equation says that the two unit axes lie on the same line through the fixed point \(s/r=\pm1\) on the unit circle. Both differ from that point, so they coincide. In either case the auxiliary harmonic forms are repeated.
- With opposite signed ratios, the same comparison gives opposite unit doubled axes if \(s^2\ne r^2\). At \(s^2=r^2\), after exchanging labels if needed the two nonzero left codes are \(a_1^2-1\) and \(a_2^2+1\). Writing \(a_j=e^{\mathrm i\theta_j}\), their phases modulo \(\pi\) are \(\theta_1+\pi/2\) and \(\theta_2\). Proportionality forces the same opposite doubled axes. Thus the two auxiliary shapes form a reflected pair.

A repeat in \(B\) would make its fundamental rank one, so the \(A\) doubles would also have rank one. The same proportional-code classification just applied to \(A\) would then require a principal landing, a repeated harmonic form, or harmonic rank four. The reflected \(B\) alternative is excluded by (2). This leaves only the opposite principal-landing branch already covered by its rank theorem.
