import KSFullHeldDouble

namespace KSHeld
open Filter Topology KSUniform KSSpecialize
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSRegular (FiniteAt)
open scoped Classical
variable {J : Type} {p : V} {ρ : V → V}

open KSLiftBezout (around regular translateZero centered)
variable (t : ContDiff ℂ ω ρ)

include t in
theorem first (p : V) (b : Bool) {u : Period} (h : u ∈ labels (ρ p) b) :
    ∃ a r : V → Period → ℂ, around p a ∧ around p r ∧
    ∀ᶠ z in 𝓝 p, combines (ρ z) b (a z) (r z) u := by
  obtain ⟨a,r,t'⟩ := one b h
  refine ⟨_,_,regular t p a,regular t p r,?_⟩
  filter_upwards [(translateZero t p).eventually t'] with z w
  rw [show centered p ρ z+ρ p=ρ z from sub_add_cancel _ _] at w
  exact w

include t in
theorem pair (p : V) {u : Γ} (h : u ∈ both (ρ p)) :
    ∃ a b c d : V → Γ → ℂ, around p a ∧ around p b ∧ around p c ∧ around p d ∧
    ∀ᶠ z in 𝓝 p, coupled (ρ z) (a z) (b z) (c z) (d z) u := by
  obtain ⟨a,b,c,d,t'⟩ := two h
  refine ⟨_,_,_,_,regular t p a,regular t p b,regular t p c,regular t p d,?_⟩
  filter_upwards [(translateZero t p).eventually t'] with z w
  rw [show centered p ρ z+ρ p=ρ z from sub_add_cancel _ _] at w
  exact w

end
end KSHeld