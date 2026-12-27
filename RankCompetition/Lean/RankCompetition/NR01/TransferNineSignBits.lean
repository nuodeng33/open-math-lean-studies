module

public import RankCompetition.NR01.TransferNinePaintStep

/-! Unknown minor signs allow either sign in a cut.
Every nonzero coordinate of the cofactor vector lies
in the appropriate mask. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice RankCompetition.NR01.Gale.Flag
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine.Signs

variable {V : Submodule ℝ E} {p : Equiv.Perm Label} {C : Panel V}
  {s : Paint} {q : Quad} {j : Label}

lemma Paint.piece_bit (b : Bool) (i k : Label) :
    (Paint.piece b i).testBit k.val = true ↔ i = k ∧ b ≠ true := by
  cases b <;> simp [Paint.piece,Nat.testBit_two_pow,Fin.ext_iff]

lemma Accurate.left_bit (h : Accurate C p s) (hq : q.good)
    (hz : 0 < vector C p q j) : (s.left q).testBit (p j).val = true := by
  have hi : q.contains (p j) := by
    by_contra hh
    exact hz.ne' ((vector_narrow C p q).off _ hh)
  have hx := (components C p q hq)
  have hh : 0 < vector C p q (p.symm (p j)) := by rw [p.symm_apply_apply];exact hz
  simp only [Paint.left,Nat.testBit_or,Bool.or_eq_true,Paint.piece_bit]
  rcases hi with hi|hi|hi|hi
  · rw [hi,hx.1] at hh
    exact .inl (.inl (.inl ⟨hi.symm,fun h' => hh.not_ge (h.neg _ _ _ h').le⟩))
  · rw [hi,hx.2.1,neg_pos] at hh
    exact .inl (.inl (.inr ⟨hi.symm,fun h' => hh.not_ge (h.pos _ _ _ h').le⟩))
  · rw [hi,hx.2.2.1] at hh
    exact .inl (.inr ⟨hi.symm,fun h' => hh.not_ge (h.neg _ _ _ h').le⟩)
  rw [hi,hx.2.2.2,neg_pos] at hh
  exact .inr ⟨hi.symm,fun h' => hh.not_ge (h.pos _ _ _ h').le⟩

lemma Accurate.right_bit (h : Accurate C p s) (hq : q.good)
    (hz : vector C p q j < 0) : (s.right q).testBit (p j).val = true := by
  have hi : q.contains (p j) := by
    by_contra hh
    exact hz.ne ((vector_narrow C p q).off _ hh)
  have hx := components C p q hq
  have hh : vector C p q (p.symm (p j)) < 0 := by rw [p.symm_apply_apply];exact hz
  simp only [Paint.right,Nat.testBit_or,Bool.or_eq_true,Paint.piece_bit]
  rcases hi with hi|hi|hi|hi
  · rw [hi,hx.1] at hh
    exact .inl (.inl (.inl ⟨hi.symm,fun h' => hh.not_ge (h.pos _ _ _ h').le⟩))
  · rw [hi,hx.2.1,neg_neg_iff_pos] at hh
    exact .inl (.inl (.inr ⟨hi.symm,fun h' => hh.not_ge (h.neg _ _ _ h').le⟩))
  · rw [hi,hx.2.2.1] at hh
    exact .inl (.inr ⟨hi.symm,fun h' => hh.not_ge (h.pos _ _ _ h').le⟩)
  rw [hi,hx.2.2.2,neg_neg_iff_pos] at hh
  exact .inr ⟨hi.symm,fun h' => hh.not_ge (h.neg _ _ _ h').le⟩

theorem witness (g : General V) {L : List ℕ} (h : ∀ m ∈ L, Occurs V p m)
    {A B : ℕ} (hc : (A,B) ∈ Paint.generated L) :
    ∃ z ∈ V, z ≠ 0 ∧ (support z).card = 4 ∧
      (∀ j, 0 < z j → A.testBit (p j).val = true) ∧
      (∀ j, z j < 0 → B.testBit (p j).val = true) := by
  obtain ⟨C,hC⟩ := run g h
  obtain ⟨m,_,hm⟩ := List.mem_filterMap.mp hc
  unfold Paint.cut at hm
  dsimp only at hm
  split at hm
  · rename_i hi
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    obtain ⟨k,hk⟩ := hC.fore hi.1 hi.2.1
    have hn : vector C p (decode m) ≠ 0 := fun he => hk.ne' (congrFun he k)
    exact ⟨_,vector_mem C p (decode m),hn,((vector_narrow C p _).card g (vector_mem _ _ _) hn).1,
      fun _ hj => hC.left_bit hi.1 hj,fun _ hj => hC.right_bit hi.1 hj⟩
  contradiction

end RankCompetition.NR01.Odd.Nine.Signs
