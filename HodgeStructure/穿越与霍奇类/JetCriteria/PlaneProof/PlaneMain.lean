import PlaneRead
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace Plane

variable {K T H : Type*} [Field K] [AddCommGroup T] [Module K T]
  [Ring H] [Algebra K H] {A : Table K T H}


open Module

variable (m : Mirror A)

theorem slot_injective : Function.Injective m.u.f := by
  intro v w h
  have eq := congrArg m.u.d h
  rw [m.retr, m.retr] at eq
  simpa only [inv_smul_smul₀ m.nc] using congrArg (fun y => m.c⁻¹ • y) eq

theorem variation (h₂ : (2:K) ≠ 0) :
    LinearMap.range (LinearMap.id - flip m) = m.u.f.range := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨m.r • m.u.d v, by simp [flip]⟩
  · rintro ⟨v,rfl⟩
    refine ⟨(2:K)⁻¹ • m.u.f v, ?_⟩
    rw [map_smul, LinearMap.sub_apply, LinearMap.id_apply,reverse_image,
      sub_neg_eq_add, ← two_smul K, inv_smul_smul₀ h₂]

theorem variation_rank (h₂ : (2:K) ≠ 0) :
    finrank K (LinearMap.range (LinearMap.id - flip m)) = finrank K T := by
  rw [variation m h₂, LinearMap.finrank_range_of_inj (slot_injective m)]

theorem ring_reflection (p : Couple A) (t : K)
    (h₂ : (2:K) ≠ 0) (ok : scale p t ≠ 0) (nz : t ≠ 0)
    (o : Operations A) (hf : p.f.f ∈ o.arrows) (rank : finrank K T = 2) :
    let r := graph p t h₂ ok
    let F := automorphism r
    F 1 = 1 ∧
    (∀ x, F (F x) = x) ∧
    (∀ x, F x = -x ↔ x ∈ r.u.f.range) ∧
    (∀ x, F x = x ↔ r.u.d x = 0) ∧
    (∀ x y, F (x*y) = F x * F y) ∧
    (∀ x y, A.tr (F x * F y) = A.tr (x*y)) ∧
    (∀ x y, A.eps x = 0 → A.eps y = 0 → F (x*y) = x*y) ∧
    finrank K (LinearMap.range (LinearMap.id - F.toLinearMap)) = 2 ∧
    (F.toLinearMap ∈ o.ends ↔ p.g.f ∈ o.arrows) := by
  dsimp only
  exact ⟨fixes_unit _, twice _, neg_space _ h₂, fixed _, flip_product _, flip_pair _,
    fun _ _ hx hy => positive_product _ hx hy, (variation_rank _ h₂).trans rank,
    realized p t h₂ ok o nz hf⟩

end Plane
