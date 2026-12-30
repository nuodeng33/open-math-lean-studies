import CarryRank
namespace Sections
open Module Submodule
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev Tri (V : Type*) := V × V × V
def along : Tri V →ₗ[K] V := LinearMap.fst _ _ _
def across : Tri V →ₗ[K] V := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
def topUV : Tri V →ₗ[K] V := (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)
def bottomUV : V →ₗ[K] Tri V := (LinearMap.inr _ _ _).comp (LinearMap.inr _ _ _)
def used (M : Submodule K (Tri V)) := M.map along ⊔ M.map across
def slice (M : Submodule K (Tri V)) := M ⊓ LinearMap.ker across
def pure (M : Submodule K (Tri V)) := (slice M).map along
def closedJet (M : Submodule K (Tri V)) :=
  (used M).map bottomUV ≤ M
def jNeed (M : Submodule K (Tri V)) := finrank K M - finrank K (used M)

theorem pure_mem (M : Submodule K (Tri V)) (v : V) :
    v ∈ pure M ↔ ∃ u ∈ M, u.2.1=0 ∧ u.1=v := by
  constructor
  · rintro ⟨u,⟨hu,h0⟩,hv⟩; exact ⟨u,hu,h0,hv⟩
  · rintro ⟨u,hu,h0,hv⟩; exact ⟨u,⟨hu,h0⟩,hv⟩

end
end Sections
