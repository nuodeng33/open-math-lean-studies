import FirstPoleWideControl
import FirstPoleWideEnd
import FirstPoleWideFrame

/-! Realization of the window on the original pencil. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

theorem actual_window (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t) {ω : K} (hn : ω≠0)
    (eq : A.valuation ω=oddScale A.valuation x) (small : A.valuation ω<1) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    Window A ω T (vOf Y T) (wOf Y T) (lOf Y T) (pOf Y T) (Y%ₘT) w.t w.c w.s w.r w.t⁻¹ := by
  intro w Y T
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hv := v_top hy ok.cent
  have hw := w_top hy ok.cent
  have hl := degree_drop_of_coeff (show (lOf Y T).natDegree≤7 from
    Nat.le_of_lt_succ (l_bound hy ok.cent)) ok.L7 (by decide)
  have two : A.valuation 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have three : A.valuation 3=1 := by simpa using hc.integer_unit 3 (by decide)
  obtain ⟨bt,pr⟩ := original_top x.val
  have a := bounded_section hc x ht
  rw [←eq] at a
  have ti : w.t≠0 := A.valuation.ne_zero_iff.mp (zero_lt_one.trans pole).ne'
  have tz : A.valuation w.t⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ pole
  have p := shift_bound hc x ht pole
  have f {y : K} (h : A.valuation y≤A.valuation w.t) : A.valuation (w.t⁻¹*y)≤1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left h zero_le).trans_eq
      (by rw [←map_mul,inv_mul_cancel₀ ti,map_one])
  obtain ⟨u,v⟩ := max_le_iff.mp p
  exact ⟨hn,small,inv_mul_cancel₀ ti,tz,two,f u,control_linear bt a two three hv hw tz
    (inv_mul_cancel₀ ti) (f u) (f v) (pr 5 (by decide)),hv,hw,hl,
    (modByMonic_add_div _ _).symm,a,bt,pr⟩

#print axioms actual_window
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
