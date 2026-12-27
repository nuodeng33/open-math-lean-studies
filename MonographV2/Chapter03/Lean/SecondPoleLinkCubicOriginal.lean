import SecondPoleLinkCubicLow
import SecondPoleLinkFifth
import SecondPoleLinkCoordinates
import SecondFiniteReciprocalLeading
import SecondOriginalCorrectedShift

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {R : Type} [CommRing R] [Nontrivial R]

theorem pure_reciprocal_pair (g : Grade R) {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hY : g.Good Y) (hT : g.Good T) (hV : g.Good (vOf Y T)) (hW : g.Good (wOf Y T)) :
    let Q := Y/ₘT
    let V := vOf Y T
    let U := wbar V (wOf Y T)
    g.Good (shiftR0 Q V) ∧ g.Good (shiftR1 Q V U) ∧ g.Good (shiftR2 Q V U) := by
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  have hU : g.Good U := by
    have h2 : g.pure 2 (V.coeff 6-W.coeff 2) := by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (hV 6)) (g.neg (hW 2))
    have h1 : g.pure 1 (V.coeff 5-W.coeff 1) := by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (hV 5)) (g.neg (hW 1))
    exact g.good_add (g.good_add (g.high (by decide)) (g.mono h2))
      (by simpa only [pow_one] using g.mono h1)
  have hQ : g.Good Q := (g.good_div_mod Y T hY hT ht.monic (by rw [ht.degree])).1
  have hv : Centered V 8 := v_top hy ht
  have h8 : V.natDegree%4=0 := by rw [hv.degree]
  have h0 := g.good_div_mod Q V hQ hV hv.monic h8
  have h1 := g.good_div_mod (U*shiftH0 Q V) V (g.good_mul hU h0.1) hV hv.monic h8
  have h2 := g.good_div_mod (U*shiftH1 Q V U) V (g.good_mul hU h1.1) hV hv.monic h8
  exact ⟨h0.2,h1.2,h2.2⟩

theorem pure_reciprocal_top {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12) :
    let Q := Y/ₘT
    let V := vOf Y T
    let W := wOf Y T
    let U := wbar V W
    let R₃ := shiftR3 Q V U
    R₃.coeff 6= -(2*W.coeff 2-V.coeff 6) ∧ R₃.coeff 5= -(2*W.coeff 1-V.coeff 5) := by
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  have hQ : Centered Q 20 := div_centered hy ht (by decide) (by decide)
  have hv : Centered V 8 := v_top hy ht
  have hu : Centered U 4 := wbar_top _ _
  have q := finite_centered_div_offset23 hy ht (by decide) (by decide)
  have v := finite_centered_div_offset23 hQ ht (by decide) (by decide)
  have w := finite_centered_div_offset23 ht hv (by decide) (by decide)
  change Q.coeff 18=Y.coeff 30-T.coeff 10 ∧ Q.coeff 17=Y.coeff 29-T.coeff 9 at q
  change V.coeff 6=Q.coeff 18-T.coeff 10 ∧ V.coeff 5=Q.coeff 17-T.coeff 9 at v
  change W.coeff 2=T.coeff 10-V.coeff 6 ∧ W.coeff 1=T.coeff 9-V.coeff 5 at w
  have u2 : U.coeff 2=V.coeff 6-W.coeff 2 := by
    unfold U wbar
    rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
    norm_num
  have u1 : U.coeff 1=V.coeff 5-W.coeff 1 := by
    unfold U wbar
    rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
    norm_num
  have h := second_finite_reciprocal_leading hQ hv hu (T.coeff 10) (T.coeff 9) (Y.coeff 30)
    (Y.coeff 29) q.1 q.2 (by rw [v.1,q.1];ring) (by rw [v.2,q.2];ring)
    (by rw [u2,w.1,v.1,q.1];ring) (by rw [u1,w.2,v.2,q.2];ring)
  dsimp only
  rw [h.1,h.2.1,w.1,w.2,v.1,v.2,q.1,q.2]
  constructor <;> ring

variable [Algebra ℚ R]

theorem pure_reciprocal_original {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (j : ℕ) (hj : j=5 ∨ j=6) :
    let T := sectionT Y w
    let Q := Y/ₘT
    let V := vOf Y T
    let U := wbar V (wOf Y T)
    (secS Y w).coeff j=(shiftR0 Q V).coeff j+w.x*(shiftR1 Q V U).coeff j+
      w.x^2*(shiftR2 Q V U).coeff j+w.x^3*(shiftR3 Q V U).coeff j+
      (if j=6 then w.f else w.g)*w.u-w.x*(if j=6 then w.s else w.r) := by
  let z := {w with t:=0,c:=0,s:=0,r:=0,u:=0}
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let U := wbar V (wOf Y T)
  have h := actual_second_corrected_shift hy w
  have hz : (secS Y w).coeff j=(secS Y z).coeff j+
      (if j=6 then w.f else w.g)*w.u-w.x*(if j=6 then w.s else w.r) := by
    have ht := erase_t hy w j (by omega)
    rw [show (secS Y z).coeff j=_ from ht.symm]
    rcases hj with rfl|rfl
    · exact h.2.1
    exact h.1
  have ht : Centered T 12 := section_center Y w
  have hQ : Centered Q 20 := div_centered hy ht (by decide) (by decide)
  have hv : Centered V 8 := v_top hy ht
  have hu : Centered U 4 := wbar_top _ _
  have hq : secQuot Y z=Q := by
    change Y/ₘ(T+C 0*wOf Y T+C 0*X^2+C 0*X+C 0)=Y/ₘT
    simp only [map_zero,zero_mul,add_zero]
  have hc : secC Y z=V-C w.x*U := by
    change V-(C w.x*U+C 0)=V-C w.x*U
    rw [map_zero,add_zero]
  dsimp only
  rw [hz,secS,hq,hc,variable_octic_high hQ.degree.le hv hu w.x j (by omega)]

#print axioms pure_reciprocal_pair
#print axioms pure_reciprocal_top
#print axioms pure_reciprocal_original

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

