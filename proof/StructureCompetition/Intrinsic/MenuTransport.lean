module

public import StructureCompetition.Intrinsic.Intermediate

/-! Transport the exact family of finite menu errors along a bijection, also for empty index types. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Contact

variable {X : Type*} [PseudoMetricSpace X] {α β : Type*} {A : α → Set X} {B : β → Set X}

theorem move_menu (e : α ≃ β) (h : ∀ i, A i = B (e i))
    (K : Set X) (S : Finset α) (hs : S.Nonempty) :
    menuErr A K S hs = menuErr B K (S.map e.toEmbedding) (Finset.map_nonempty.mpr hs) := by
  have eq : menuPointErr A S hs =
      menuPointErr B (S.map e.toEmbedding) (Finset.map_nonempty.mpr hs) := by
    ext x
    rw [menuPointErr,menuPointErr,Finset.inf'_map]
    simp only [Function.comp_def,strategyErr,closedAttainable,h,Equiv.toEmbedding_apply]
  rw [menuErr,eq,menuErr]

theorem move_values (e : α ≃ β) (h : ∀ i, A i = B (e i))
    (K : Set X) (j : ℕ) (r : ℝ) :
    (∃ (S : Finset α) (hs : S.Nonempty), S.card ≤ j ∧ r = menuErr A K S hs) →
    (∃ (T : Finset β) (ht : T.Nonempty), T.card ≤ j ∧ r = menuErr B K T ht) := by
  rintro ⟨S,hs,le,rfl⟩
  exact ⟨S.map e.toEmbedding,Finset.map_nonempty.mpr hs,by rwa [Finset.card_map],
    move_menu e h K S hs⟩

theorem move_all (e : α ≃ β) (h : ∀ i, A i = B (e i)) (K : Set X) :
    (∀ j, W A K j = W B K j) ∧ W_inf A K = W_inf B K := by
  constructor
  · intro j
    unfold W
    apply congrArg sInf
    ext r
    exact ⟨move_values e h K j r,move_values e.symm
      (fun i => by rw [h,e.apply_symm_apply]) K j r⟩
  have eq : (⋃ i, A i) = ⋃ i, B i := by
    simp_rw [h]
    exact e.surjective.iUnion_comp B
  rw [W_inf,W_inf,globalClosure,globalClosure,eq]

end Contact

end
end StructureCompetition.Intrinsic
