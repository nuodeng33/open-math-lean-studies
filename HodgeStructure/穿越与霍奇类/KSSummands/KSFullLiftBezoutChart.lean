import KSFullLiftBezoutDouble

namespace KSLiftBezout
open Filter Topology KSUniform KSSpecialize
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSRegular (FiniteAt)
variable {J : Type} {p : V} {ρ : V → V}

def around (p : V) (x : V → J → ℂ) :=
  ∀ᶠ z in 𝓝 p, ∀ j, KSRegular.germ z (fun y => x y j)

def centered (p : V) (ρ : V → V) (z : V) := ρ z - ρ p
def coeff (p : V) (ρ : V → V) (a : Family J) := a.val ∘ centered p ρ

variable (t : ContDiff ℂ ω ρ)

include t in
theorem translateZero (p : V) : Tendsto (centered p ρ) (𝓝 p) (𝓝 0) := by
  simpa only [sub_self] using!
    ((t.sub (contDiff_const (c:=ρ p))).continuous.continuousAt (x:=p)).tendsto

include t in
theorem regular (p : V) (a : Family J) : around p (coeff p ρ a) := by
  have h : ContDiff ℂ ω (centered p ρ) := t.sub contDiff_const
  have e : uniform a.val := a.property
  filter_upwards [(translateZero t p).eventually (eventually_eventually_nhds.mpr e)] with z m j
  exact KSRegular.germ.pre h (m.mono fun _ r => r j)

include t in
theorem first (p : V) (b : Bool) (h : labels (ρ p) b=∅) :
    ∃ a r : V → Period → ℂ, around p a ∧ around p r ∧
    ∀ᶠ z in 𝓝 p, combines (ρ z) b (a z) (r z) id := by
  obtain ⟨a,r,t'⟩ := one b h
  refine ⟨_,_,regular t p a,regular t p r,?_⟩
  filter_upwards [(translateZero t p).eventually t'] with z w
  rw [show centered p ρ z+ρ p=ρ z from sub_add_cancel _ _] at w
  exact w

include t in
theorem pair (p : V) (h : both (ρ p)=∅) :
    ∃ a b c d : V → Γ → ℂ, around p a ∧ around p b ∧ around p c ∧ around p d ∧
    ∀ᶠ z in 𝓝 p, coupled (ρ z) (a z) (b z) (c z) (d z) := by
  obtain ⟨a,b,c,d,t'⟩ := two h
  refine ⟨_,_,_,_,regular t p a,regular t p b,regular t p c,regular t p d,?_⟩
  filter_upwards [(translateZero t p).eventually t'] with z w
  rw [show centered p ρ z+ρ p=ρ z from sub_add_cancel _ _] at w
  exact w

end
end KSLiftBezout