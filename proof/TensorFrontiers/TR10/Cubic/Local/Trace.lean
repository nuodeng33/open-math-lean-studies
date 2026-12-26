module

public import TensorFrontiers.TR10.Cubic.Local.Mixed

/-! A single missing triangle obstructs simultaneous lifting of three mixed entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Local

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]
  {σ : Place R} {T : Cube ι} {p : κ → ι → ℂ} {c : κ → ℂ}

open scoped Matrix
variable [DecidableEq ι] [DecidableEq κ]
  {i : ι} {A : κ → ℂ} {s : Run σ T p c} {C : Chart p c i A}
variable {j k : ι} {B D : κ → ℂ} {J : Chart p c j B} {K' : Chart p c k D}
  {X : Center s C} {Y : Center s J} {Z : Center s K'}

def Trace (p : κ → ι → ℂ) (c : κ → ℂ)
    (i j k : ι) (A B D : κ → ℂ) :=
  ∑ t, c t * (A t * p t j * p t k + p t i * B t * p t k + p t i * p t j * D t)

def Drift (s : Run σ T p c) (i : ι) (A : κ → ℂ) (x : κ → R) (r : R) :=
  ∀ t, p t i = 0 → ∃ u, r * x t = s.ε * u ∧ σ.res u = A t

theorem Active.drift (a : Active X) {r : R} (h : ∃ u, σ.res u = 1 ∧ a.d * r = s.ε * u) :
    Drift s i A X.f r := by
  obtain ⟨u,hu,he⟩ := h
  intro t ht
  have hS : t ∉ C.S := fun h' => (C.support _).mp h' ht
  refine ⟨u * a.u t,?_,?_⟩
  · rw [a.outside _ hS,← mul_assoc,mul_comm r,he,mul_assoc]
  rw [map_mul,hu,one_mul,a.residue _ hS]

omit [DecidableEq κ] in
theorem trace_zero [IsDomain R] {r : R} (hr : σ.res r = 0)
    {x y z : κ → R} (hx : At s i x) (hy : At s j y) (hz : At s k z)
    (hi : Drift s i A x r) (hj : Drift s j B y r) (hk : Drift s k D z r)
    (hole : ∀ t, p t i = 0 ∨ p t j = 0 ∨ p t k = 0) :
    Trace p c i j k A B D = 0 := by
  have aux (t) : ∃ a : R, r * (s.w t * x t * y t * z t) = s.ε * a ∧
      σ.res a = c t * (A t * p t j * p t k + p t i * B t * p t k + p t i * p t j * D t) := by
    rcases hole t with h|h|h
    · obtain ⟨u,he,hu⟩ := hi t h
      refine ⟨s.w t * u * y t * z t,?_,?_⟩
      · rw [show r * (s.w t * x t * y t * z t) = s.w t * (r * x t) * y t * z t by ring,he]
        ring
      simp only [map_mul, s.redw,hu,at_red hy,at_red hz,h]
      ring
    · obtain ⟨u,he,hu⟩ := hj t h
      refine ⟨s.w t * x t * u * z t,?_,?_⟩
      · rw [show r * (s.w t * x t * y t * z t) = s.w t * x t * (r * y t) * z t by ring,he]
        ring
      simp only [map_mul, s.redw,hu,at_red hx,at_red hz,h]
      ring
    obtain ⟨u,he,hu⟩ := hk t h
    refine ⟨s.w t * x t * y t * u,?_,?_⟩
    · rw [show r * (s.w t * x t * y t * z t) = s.w t * x t * y t * (r * z t) by ring,he]
      ring
    simp only [map_mul, s.redw,hu,at_red hx,at_red hy,h]
    ring
  choose a ha hσ using aux
  obtain ⟨u,hu⟩ := hx.dvd hy hz
  have he : s.ε * ∑ t, a t = s.ε * (r * u) := by
    rw [Finset.mul_sum]
    simp only [← ha,← Finset.mul_sum]
    change r * form s.w x y z = _
    rw [hu,mul_left_comm]
  have he' := congrArg σ.res (mul_left_cancel₀ s.nz he)
  simpa only [map_sum,map_mul,hr,zero_mul,hσ,Trace] using he'

end TensorFrontiers.TR10.Cubic.Local
