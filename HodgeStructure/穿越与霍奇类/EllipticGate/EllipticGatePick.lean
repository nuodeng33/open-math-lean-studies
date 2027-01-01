import EllipticGateMask
open Set Filter Topology Module StructureCompetition SupportChoice
noncomputable section
namespace EllipticGate

variable {I H T B : Type} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  (s : System ℂ H I) (π : H →ₗ[ℂ] T) (m : B → Set I)

theorem cofinal (ho : Omits m) (i : I) : ∃ a : B, response s π m a = output s π (except i) := by
  obtain ⟨a,ha⟩ := ho.enough i
  exact ⟨a,congrArg (output s π) ha⟩

def menus (i : I) : Set T := output s π (except i)

theorem all_menus [Nonempty I] (ho : Omits m) {Y : Set T}
    (hY : IsCompact Y) (hne : Y.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    W (rows (response s π m)) Y j = W (menus s π) Y j := by
  have : Nonempty (B) := ⟨(ho.enough (Classical.arbitrary I)).choose⟩
  apply le_antisymm
  · apply W_le_of_domination _ _ hY hne (fun i => ⟨0,(output s π (except i)).zero_mem⟩) _ hj
    intro i
    obtain ⟨a,h⟩ := cofinal s π m ho i
    exact ⟨a, closure_mono (by unfold rows; rw [h])⟩
  · apply W_le_of_domination _ _ hY hne (fun a => ⟨0,(response s π m a).zero_mem⟩) _ hj
    intro a
    obtain ⟨i,hi⟩ := ho.absent a
    exact ⟨i,closure_mono (show (response s π m a : Set T) ⊆ menus s π i from growing s π hi)⟩

end EllipticGate
