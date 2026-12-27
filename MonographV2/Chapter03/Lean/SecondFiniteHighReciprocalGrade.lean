import SecondFiniteLowProgram
import SecondFiniteReciprocalLeading
import SecondOriginalHConstant
import SecondOriginalCorrectedShift

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1400000
variable {R:Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]

/-- True high quotient is computed with the original t shift and the other
three shifts zero. These are the monic ingredients of the original
reciprocal cubic, with the independent mixed input e=xh. -/
def finiteHighQ (Y:R[X]) (w:RowInput R) (e:R):R[X]:=
  Y/ₘfiniteLowD Y {w with c:=0,s:=0,r:=0} e

def finiteHighV (Y:R[X]) (w:RowInput R) (e:R):R[X]:=vOf Y (finiteLowT Y w e)

def finiteHighU (Y:R[X]) (w:RowInput R) (e:R):R[X]:=
  wbar (finiteHighV Y w e) (wOf Y (finiteLowT Y w e))

/-- The exact physical cubic coefficients of S6,S5,S3 with c,s,r,u zero.
Every coefficient is a genuine iterated monic remainder. -/
theorem finiteHighReciprocal_actual {Y:R[X]} (hy:Centered Y 32) (w:RowInput R)
    (j:ℕ) (hj:4<j∨j=3):
    let e:=w.x*hOf Y (sectionT Y {w with x:=0})
    let z:RowInput R:={w with c:=0,s:=0,r:=0,u:=0}
    let Q:=finiteHighQ Y w e
    let V:=finiteHighV Y w e
    let U:=finiteHighU Y w e
    (secS Y z).coeff j=(shiftR0 Q V).coeff j+w.x*(shiftR1 Q V U).coeff j+
      w.x^2*(shiftR2 Q V U).coeff j+w.x^3*(shiftR3 Q V U).coeff j:=by
  dsimp only
  let e:=w.x*hOf Y (sectionT Y {w with x:=0})
  let z:RowInput R:={w with c:=0,s:=0,r:=0,u:=0}
  let Q:=finiteHighQ Y w e
  let V:=finiteHighV Y w e
  let U:=finiteHighU Y w e
  have hT:finiteLowT Y w e=sectionT Y w:=by
    rw [actual_original_x_section hy w]
    unfold finiteLowT e
    rw [map_neg]
    ring
  have hQ:Q=secQuot Y z:=by
    unfold Q finiteHighQ finiteLowD secQuot secD secW
    have H:finiteLowT Y {w with c:=0,s:=0,r:=0} e=finiteLowT Y w e:=rfl
    rw [H,hT]
    rfl
  have hV:V=secV Y z:=by unfold V finiteHighV secV;rw [hT];rfl
  have hU:U=wbar (secV Y z) (secW Y z):=by
    change wbar V (wOf Y (finiteLowT Y w e))=wbar (secV Y z) (secW Y z)
    rw [hV,hT]
    rfl
  have hC:secC Y z=V-C w.x*U:=by
    unfold secC cFactor lowCorr
    rw [←hU,←hV]
    change V-(C w.x*U+C (0:R))=V-C w.x*U
    rw [map_zero,add_zero]
  have hQc:Centered Q 20:=by rw [hQ];exact div_centered hy (secD_center hy z) (by decide) (by decide)
  have hVc:Centered V 8:=by rw [hV];exact v_top hy (section_center Y z)
  have hUc:Centered U 4:=by rw [hU];exact wbar_top _ _
  change (secS Y z).coeff j=_
  unfold secS
  rw [←hQ,hC]
  exact variable_octic_high hQc.degree.le hVc hUc w.x j hj

/-- All four actual reciprocal cubic polynomials have the same grade.
The small-direction valuation bound and the formal polynomial lift are
both consumers. There is no expansion of the original high rows. -/
theorem finiteHighReciprocal_good (g:Grade R) (rat0:∀ q:ℚ,g.pure 0 (algebraMap ℚ R q))
    {Y:R[X]} (hy:Centered Y 32) (hY:g.Good Y) (w:RowInput R) (e:R)
    (ha:g.pure 10 w.a) (hb:g.pure 9 w.b) (hd:g.pure 8 w.d)
    (hf:g.pure 6 w.f) (hg:g.pure 5 w.g) (he:g.pure 3 e) (ht:g.pure 0 w.t):
    let Q:=finiteHighQ Y w e
    let V:=finiteHighV Y w e
    let U:=finiteHighU Y w e
    g.Good (shiftR0 Q V) ∧ g.Good (shiftR1 Q V U) ∧ g.Good (shiftR2 Q V U) ∧ g.Good (shiftR3 Q V U):=by
  dsimp only
  let T:=finiteLowT Y w e
  let W:=wOf Y T
  let Q:=finiteHighQ Y w e
  let V:=finiteHighV Y w e
  let U:=finiteHighU Y w e
  have hT:g.Good T:=by
    unfold T finiteLowT
    apply g.good_add (finite_high_section_zero_good g rat0 hy hY {w with x:=0} ha hb hd hf hg rfl)
    apply g.mono
    unfold half
    exact g.neg (g.mul (rat0 (1/2)) he)
  have hTc:Centered T 12:=finiteLowT_center Y w e
  have hdiv:=finite_high_graded_div g hy hTc hY hT
  have hV:g.Good V:=hdiv.1
  have hW:g.Good W:=hdiv.2.2.1
  have hVc:Centered V 8:=v_top hy hTc
  have hUc:Centered U 4:=wbar_top _ _
  have hU:g.Good U:=by
    unfold U finiteHighU wbar
    change g.Good (X^4+C ((V.coeff 6)-(W.coeff 2))*X^2+C ((V.coeff 5)-(W.coeff 1))*X)
    have h2:g.pure 2 (V.coeff 6-W.coeff 2):=by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (hV 6)) (g.neg (hW 2))
    have h1:g.pure 1 (V.coeff 5-W.coeff 1):=by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (hV 5)) (g.neg (hW 1))
    exact g.good_add (g.good_add (g.high (by decide)) (g.mono h2))
      (by simpa only [pow_one] using g.mono h1)
  let D:=finiteLowD Y {w with c:=0,s:=0,r:=0} e
  have hD:g.Good D:=by
    unfold D finiteLowD dFactor
    change g.Good (T+C w.t*W+C 0*X^2+C 0*X+C 0)
    simp only [map_zero,zero_mul,add_zero]
    exact g.good_add hT (g.good_mul (g.constant ht) hW)
  have hDc:Centered D 12:=finiteLowD_center hy {w with c:=0,s:=0,r:=0} e
  have hQ:g.Good Q:=(g.good_div_mod Y D hY hD hDc.monic (by rw [hDc.degree])).1
  have h8:V.natDegree%4=0:=by rw [hVc.degree]
  have h0:=g.good_div_mod Q V hQ hV hVc.monic h8
  have h1:=g.good_div_mod (U*shiftH0 Q V) V (g.good_mul hU h0.1) hV hVc.monic h8
  have h2:=g.good_div_mod (U*shiftH1 Q V U) V (g.good_mul hU h1.1) hV hVc.monic h8
  have h3:=g.good_div_mod (U*shiftH2 Q V U) V (g.good_mul hU h2.1) hV hVc.monic h8
  exact ⟨h0.2,h1.2,h2.2,h3.2⟩

/-- Exact original leading coefficients in the shifted a,b coordinates.
The mixed high C3 expression is denominator-cleared: 3K3=30a8 b8−8H.
This proves the printed cubic leading identity structurally. -/
theorem finiteHighReciprocal_leading {Y:R[X]} (hy:Centered Y 32) (w:RowInput R):
    let e:=w.x*hOf Y (sectionT Y {w with x:=0})
    let Q:=finiteHighQ Y w e
    let V:=finiteHighV Y w e
    let U:=finiteHighU Y w e
    let R3:=shiftR3 Q V U
    let a8:=8*w.a-3*Y.coeff 30
    let b8:=8*w.b-3*Y.coeff 29
    let H:=120*w.a*w.b-45*(w.a*Y.coeff 29+w.b*Y.coeff 30)+16*Y.coeff 30*Y.coeff 29+Y.coeff 27
    R3.coeff 6= -a8 ∧ R3.coeff 5= -b8 ∧
    3*(8*R3.coeff 3-Y.coeff 29*R3.coeff 6-Y.coeff 30*R3.coeff 5)=30*a8*b8-8*H:=by
  dsimp only
  let e:=w.x*hOf Y (sectionT Y {w with x:=0})
  let z:RowInput R:={w with c:=0,s:=0,r:=0,u:=0}
  let Q:=finiteHighQ Y w e
  let V:=finiteHighV Y w e
  let U:=finiteHighU Y w e
  let W:=secW Y w
  let R3:=shiftR3 Q V U
  have hT:finiteLowT Y w e=sectionT Y w:=by
    rw [actual_original_x_section hy w]
    unfold finiteLowT e
    rw [map_neg]
    ring
  have hQ:Q=secQuot Y z:=by
    unfold Q finiteHighQ finiteLowD secQuot secD secW
    have H:finiteLowT Y {w with c:=0,s:=0,r:=0} e=finiteLowT Y w e:=rfl
    rw [H,hT]
    rfl
  have hV:V=secV Y w:=by unfold V finiteHighV secV;rw [hT]
  have hU:U=wbar V W:=by unfold U finiteHighU W secW;rw [hT]
  have hQc:Centered Q 20:=by rw [hQ];exact div_centered hy (secD_center hy z) (by decide) (by decide)
  have hVc:Centered V 8:=by rw [hV];exact v_top hy (section_center Y w)
  have hUc:Centered U 4:=by rw [hU];exact wbar_top _ _
  have hD:=secD_center hy z
  have D10:(secD Y z).coeff 10=w.a:=by
    unfold secD secW
    rw [dFactor_high (j:=10) (w_top hy (section_center Y z)) _ _ _ _ (by decide)]
    exact (sectionT_ok hy z).a
  have D9:(secD Y z).coeff 9=w.b:=by
    unfold secD secW
    rw [dFactor_high (j:=9) (w_top hy (section_center Y z)) _ _ _ _ (by decide)]
    exact (sectionT_ok hy z).b
  have hQtop:=finite_centered_div_offset23 hy hD (by decide) (by decide)
  change (secQuot Y z).coeff 18=Y.coeff 30-(secD Y z).coeff 10 ∧
    (secQuot Y z).coeff 17=Y.coeff 29-(secD Y z).coeff 9 at hQtop
  rw [D10,D9,←hQ] at hQtop
  have hv:=actual_second_H_constant hy w
  change (secV Y w).coeff 6=Y.coeff 30-2*w.a ∧ (secV Y w).coeff 5=Y.coeff 29-2*w.b ∧
    W.coeff 2=3*w.a-Y.coeff 30 ∧ W.coeff 1=3*w.b-Y.coeff 29 ∧
    3*hOf Y (sectionT Y w)=120*w.a*w.b-45*(w.a*Y.coeff 29+w.b*Y.coeff 30)+16*Y.coeff 30*Y.coeff 29+Y.coeff 27 at hv
  rw [←hV] at hv
  have hu:=actual_second_wbar_high hy w
  change (wbar (secV Y w) W).coeff 2=2*Y.coeff 30-5*w.a ∧
    (wbar (secV Y w) W).coeff 1=2*Y.coeff 29-5*w.b at hu
  rw [←hV,←hU] at hu
  have h:=second_finite_reciprocal_leading hQc hVc hUc w.a w.b (Y.coeff 30) (Y.coeff 29)
    hQtop.1 hQtop.2 hv.1 hv.2.1 hu.1 hu.2
  change R3.coeff 6=3*Y.coeff 30-8*w.a ∧ R3.coeff 5=3*Y.coeff 29-8*w.b ∧
    R3.coeff 3=2*U.coeff 1*U.coeff 2-V.coeff 3 at h
  change R3.coeff 6= -(8*w.a-3*Y.coeff 30) ∧ R3.coeff 5= -(8*w.b-3*Y.coeff 29) ∧ _
  refine ⟨by rw [h.1];ring,by rw [h.2.1];ring,?_⟩
  have hH:=hv.2.2.2.2
  unfold hOf at hH
  change 3*((secV Y w).coeff 3-(secV Y w).coeff 6*W.coeff 1-(secV Y w).coeff 5*W.coeff 2+2*W.coeff 2*W.coeff 1)=_ at hH
  rw [←hV,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1] at hH
  rw [h.1,h.2.1,h.2.2,hu.1,hu.2]
  linear_combination -8*hH

#print axioms finiteHighReciprocal_actual
#print axioms finiteHighReciprocal_good
#print axioms finiteHighReciprocal_leading
end
end MultiplicationBudget.BRowBridge
