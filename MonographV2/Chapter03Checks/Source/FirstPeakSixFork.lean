import FirstPeakSixAbove
import FirstPeakSixBalance

/-! Sharp unconditional alternatives on the sixth high chart with the quartic unbounded. The larger displacement is strictly separated in both cases. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K}
    (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (a : A.valuation w.a<1) (b : A.valuation w.b<1)
    (f : A.valuation w.f=1) (g : A.valuation w.g<1) (t : 1<A.valuation w.t)

include h hc a b f g t

theorem sixth_fork :
    let v := A.valuation
    (1<v w.s ∧ v w.s<v w.t ∧ v w.r<v w.s ∧ v w.t<v w.c ∧
      v w.c<v w.t^2 ∧ v w.c*v w.s=v w.t^2) ∨
    (v w.s=v w.t^2 ∧ v w.c<v w.s ∧ v w.r<v w.s ∧
      reads A (w.s⁻¹*w.t^2) (-red A w.f/3)) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  have high : A.valuation w.r≤max (A.valuation w.t) (A.valuation w.s) := by
    by_contra! hr
    obtain ⟨p,q⟩ := max_lt_iff.mp hr
    have m := lens_of (t.trans p) p.le q.le le_rfl
    have rn := A.valuation.pos_iff.mp (zero_lt_one.trans (t.trans p))
    have z : A.valuation (w.r⁻¹*w.r)=1 := by rw [inv_mul_cancel₀ rn,map_one]
    have low : A.valuation (w.r⁻¹*w.t)<1 := by
      rw [map_mul,map_inv₀,inv_mul_lt_iff₀ (A.valuation.pos_iff.mpr rn),mul_one]
      exact p
    have kill := (abrupt_limits h hc m low (.inr z)).2.2.1
    exact ((red_vanish m.r).mp kill).ne z
  rcases le_or_gt (A.valuation w.s) (A.valuation w.t) with p|p
  · rw [max_eq_left p] at high
    exact .inl (sixth_balance h hc a b f g t (lens_of t le_rfl p high))
  rw [max_eq_right p.le] at high
  obtain ⟨hc',hr,r⟩ := sixth_above h hc a b t p high
  have n : red A w.f≠0 := fun e => ((red_vanish h.f).mp e).ne f
  have u := unit_read r (div_ne_zero (neg_ne_zero.mpr n) (by norm_num))
  have z := zero_lt_one.trans (t.trans p)
  rw [map_mul,map_inv₀,map_pow,inv_mul_eq_one₀ z.ne'] at u
  rw [map_mul,map_inv₀,inv_mul_lt_iff₀ z,mul_one] at hc' hr
  exact .inr ⟨u,hc',hr,r⟩

#print axioms sixth_fork
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
