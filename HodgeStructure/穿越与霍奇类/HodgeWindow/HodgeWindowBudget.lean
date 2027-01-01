import HodgeWindowRows

namespace HodgeWindow

variable {K : Type*} [Field K] {I : Type*} [Fintype I]
  {B : Type*} (q : B → ℕ)

theorem depth_needed (z : Slot q → I → K) (hinj : Function.Injective (rows q z)) :
    ∃ b, 2 ≤ q b := by
  by_contra h
  have nil : rows q z (1,0) = 0 := by
    ext s
    have hn : ¬ 2 ≤ q s.1 := fun v => h ⟨s.1, v⟩
    have he : s.2.val = 0 := by have := s.2.isLt; omega
    change pairing (z s) 0 + 1 * quadratic q z s = 0
    simp [pairing, quadratic, he]
  have he := hinj (nil.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst he)

theorem reserve {J : Type*} [Fintype J] [Nonempty J] [Fintype B] (s : Slot q)
    (h : Fintype.card J + 1 ≤ ∑ b, q b) :
    ∃ u : Slot q → J, Function.Surjective (fun i : {a : Slot q // a ≠ s} => u i) := by
  classical
  have hk : Fintype.card J ≤ Fintype.card {a : Slot q // a ≠ s} := by
    rw [Fintype.card_subtype_compl (fun a => a = s), Fintype.card_subtype_eq,
      slot_sum]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hk
  let emb : J ↪ Slot q := g.trans (Function.Embedding.subtype _)
  refine ⟨Function.invFun emb, fun j => ⟨g j, ?_⟩⟩
  exact Function.leftInverse_invFun emb.injective j

end HodgeWindow
