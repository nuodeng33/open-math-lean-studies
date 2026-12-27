import FirstPoleBaseIntegral
import FirstPoleReduced
import SecondPoleLinkLowSlots

/-! The three largest remainder equations apply before a choice of
low displacement. In particular the constant coordinate may escape. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000

variable {K Γ : Type} [Field K] [CharZero K] [Algebra PencilField K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

omit [CharZero K] [Algebra PencilField K] in
theorem low_remainder (z : AffineB.Labels K) (j : ℕ) (hj : 8 < j) :
    (AffineB.F z %ₘ AffineB.twelfth z).coeff j = 0 := by
  rw [orig_rem]
  apply coeff_eq_zero_above _ hj
  exact bound_add_same ((natDegree_C_mul_le ..).trans (AffineB.octic_top z).degree.le)
    ((orig_res_low z).1.trans (by decide))

theorem displacements (hc : CenteredAtZero v) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded v (highCoeffs x.val)) (h4 : v ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size v (origInput x.val).s (origInput x.val).r) :
    let Y := AffineB.F x.val
    let w := origInput x.val
    let W := secW Y w
    1 < v w.s ∧ v w.r ≤ 1 ∧ v w.c ≤ v w.s ∧
      v (2*w.c-W.coeff 2*w.s) ≤ 1 ∧ v (w.s*W.coeff 1) ≤ 1 := by
  let Y := AffineB.F x.val
  let w := origInput x.val
  let T := sectionT Y w
  let W := wOf Y T
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have h9 : (pOf Y T).coeff 9 = (vOf Y T).coeff 6 * (pOf Y T).coeff 11 := by
    rw [ok.P9,ok.P11,mul_assoc]
  have low (j : ℕ) (hj : 8<j) :
      (Y %ₘ dFactor T W w.t w.c w.s w.r).coeff j = 0 := by
    change (Y%ₘsecD Y w).coeff j=0
    have orig : secD Y w = AffineB.twelfth x.val := (original_factors _).2
    rw [orig]
    exact low_remainder _ _ hj
  obtain ⟨a,b,c,_⟩ := SecondPole.three_low_slots hy ok.cent ok.L7 ok.P10 h9 w.t w.c w.s w.r
  rw [low 11 (by decide)] at a
  rw [low 10 (by decide)] at b
  rw [low 9 (by decide)] at c
  obtain ⟨t0,v0,w0,l0,p0,o0⟩ := Cubic.integral_divisions (Cubic.integral_model hc x ht)
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have z := row_bounds v T (vOf Y T) W (lOf Y T) (pOf Y T) (Y%ₘT) w.t w.c w.s w.r
    two t0 v0 w0 l0 p0 o0 h4 pole ⟨a,b,c⟩
  exact lower_pivots v two z pole

theorem vanishing_slope (hc : CenteredAtZero v) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded v (highCoeffs x.val)) (h4 : v ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size v (origInput x.val).s (origInput x.val).r) :
    v ((secW (AffineB.F x.val) (origInput x.val)).coeff 1)<1 := by
  obtain ⟨hs,_,_,_,hl⟩ := displacements hc x ht h4 pole
  rw [map_mul] at hl
  by_contra! h
  exact (not_lt_of_ge hl) (hs.trans_le (le_mul_of_one_le_right zero_le h))

#print axioms low_remainder
#print axioms displacements
#print axioms vanishing_slope
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
