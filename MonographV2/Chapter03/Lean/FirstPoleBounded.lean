import FirstPoleFree
import FirstPoleZero

/-! Odd first-order bounds on the actual first chart. No assumption
on the size of the constant coefficient is used. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000

variable {K Γ : Type} [Field K] [CharZero K] [Algebra PencilField K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

theorem scaled_displacements (hc : CenteredAtZero v) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded v (highCoeffs x.val)) (h4 : v ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size v (origInput x.val).s (origInput x.val).r) :
    let Y := AffineB.F x.val
    let w := origInput x.val
    let W := secW Y w
    v w.r ≤ oddScale v x ∧ v (w.s*W.coeff 1) ≤ oddScale v x := by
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
  obtain ⟨hs,_,hc',_,_⟩ := displacements hc x ht h4 pole
  obtain ⟨_,t0,v0,p0,w0,l0,o0⟩ := scaled_divisions hc x ht
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  exact odd_pivots v (oddScale v x) T (vOf Y T) W (lOf Y T) (pOf Y T) (Y%ₘT)
    w.t w.c w.s w.r t0 v0 w0 l0 p0 o0 hs hc' h4 two ⟨a,b,c⟩

theorem slope_negligible (hc : CenteredAtZero v) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded v (highCoeffs x.val)) (h4 : v ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size v (origInput x.val).s (origInput x.val).r) :
    v ((secW (AffineB.F x.val) (origInput x.val)).coeff 1)<oddScale v x := by
  have hs := (displacements hc x ht h4 pole).1
  have hl := (scaled_displacements hc x ht h4 pole).2
  rw [map_mul] at hl
  by_contra! h
  exact (not_lt_of_ge hl) (lt_of_lt_of_le
    (lt_mul_of_one_lt_left (oddScale_pos v x) hs) (mul_le_mul_of_nonneg_left h zero_le))

#print axioms scaled_displacements
#print axioms slope_negligible
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
