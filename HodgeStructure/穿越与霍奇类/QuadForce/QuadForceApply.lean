import QuadForceSpan
import Mathlib.LinearAlgebra.Projection

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)
variable {I : Type*} (ρ : I → V ≃ₗ[K] V)

def stable (L : Submodule K (Module.End K V)) : Prop :=
  ∀ i A, A ∈ L → (ρ i).conj A ∈ L

def split : Prop := ∀ L, stable ρ L →
  ∃ M : Submodule K (Module.End K V), IsCompl L M ∧ stable ρ M

theorem project_commutes {L M : Submodule K (Module.End K V)}
    (h : IsCompl L M) (hl : stable ρ L) (hm : stable ρ M) :
    compatible ρ (L.projection M h) := by
  intro i A
  have he := hm i _ (Submodule.sub_projection_mem h A)
  have hz := (Submodule.projection_apply_eq_zero_iff h).mpr he
  rw [map_sub,map_sub,Submodule.projection_apply_of_mem_left h
    (hl i _ (Submodule.projection_apply_mem h A))] at hz
  exact sub_eq_zero.mp hz

theorem projector (hs : split ρ) {L : Submodule K (Module.End K V)}
    (hl : stable ρ L) :
    ∃ P : Module.End K (Module.End K V), compatible ρ P ∧
       (∀ A, P A ∈ L) ∧ (∀ A, A ∈ L → P A = A) := by
  obtain ⟨M,h,hm⟩ := hs L hl
  exact ⟨L.projection M h,project_commutes ρ h hl hm,
    Submodule.projection_apply_mem h, fun _ hA => Submodule.projection_apply_of_mem_left h hA⟩

end QuadForce
