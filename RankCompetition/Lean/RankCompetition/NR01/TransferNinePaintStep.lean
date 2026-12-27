module

public import RankCompetition.NR01.TransferNinePaintRule

/-! At a known positive support a single signed minor
determines all the others. Propagate only such forced
signs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice RankCompetition.NR01.Gale.Flag
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine.Signs

variable {V : Submodule ℝ E} {p : Equiv.Perm Label} {C : Panel V}
    {s : Paint} {q : Quad}

lemma all_signs (hq : q.good) (h : PositiveOn q p (vector C p q)) :
    0 < minor C p q.b q.c q.d ∧ minor C p q.a q.c q.d < 0 ∧
    0 < minor C p q.a q.b q.d ∧ minor C p q.a q.b q.c < 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := components C p q hq
  have a := h (p.symm q.a) (by simp [Quad.contains])
  have b := h (p.symm q.b) (by simp [Quad.contains])
  have c := h (p.symm q.c) (by simp [Quad.contains])
  have d := h (p.symm q.d) (by simp [Quad.contains])
  rw [h₁] at a
  rw [h₂,neg_pos] at b
  rw [h₃] at c
  rw [h₄,neg_pos] at d
  exact ⟨a,b,c,d⟩

lemma all_reverse (hq : q.good) (h : PositiveOn q p (-(vector C p q))) :
    minor C p q.b q.c q.d < 0 ∧ 0 < minor C p q.a q.c q.d ∧
    minor C p q.a q.b q.d < 0 ∧ 0 < minor C p q.a q.b q.c := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := components C p q hq
  have a := h (p.symm q.a) (by simp [Quad.contains])
  have b := h (p.symm q.b) (by simp [Quad.contains])
  have c := h (p.symm q.c) (by simp [Quad.contains])
  have d := h (p.symm q.d) (by simp [Quad.contains])
  rw [Pi.neg_apply,h₁,neg_pos] at a
  rw [Pi.neg_apply,h₂,neg_neg] at b
  rw [Pi.neg_apply,h₃,neg_pos] at c
  rw [Pi.neg_apply,h₄,neg_neg] at d
  exact ⟨a,b,c,d⟩

lemma Accurate.follow (h : Accurate C p s) (g : General V) (hq : q.good)
    (ho : Occurs V p q.number) : Accurate C p (s.follow q) := by
  obtain ⟨y,hy,hy',hp⟩ := ho.positive
  unfold Paint.follow
  split
  · rename_i hs
    obtain ⟨i,hi⟩ := h.fore hq hs
    have ht := (vector_narrow C p q).transfer hy' g (vector_mem C p q) hy hp hi
    obtain ⟨ha,hb,hc,hd⟩ := all_signs hq ht
    exact ⟨extend_sign (r := fun x => 0 < x) h.pos ha hc,
      extend_sign (r := fun x => x < 0) h.neg hb hd⟩
  split
  · rename_i hs
    obtain ⟨i,hi⟩ := h.back hq hs
    have hn : 0 < (-vector C p q) i := by rw [Pi.neg_apply,neg_pos];exact hi
    have ht := (vector_narrow C p q).neg.transfer hy' g (V.neg_mem (vector_mem C p q)) hy hp hn
    obtain ⟨ha,hb,hc,hd⟩ := all_reverse hq ht
    exact ⟨extend_sign (r := fun x => 0 < x) h.pos hb hd,
      extend_sign (r := fun x => x < 0) h.neg ha hc⟩
  exact h

lemma Accurate.step (h : Accurate C p s) (g : General V) {m : ℕ}
    (ho : Occurs V p m) : Accurate C p (s.step m) := by
  unfold Paint.step
  dsimp only
  split
  · rename_i hs
    exact h.follow g hs.1 (hs.2.symm ▸ ho)
  exact h

lemma Accurate.pass (h : Accurate C p s) (g : General V) {L : List ℕ}
    (ho : ∀ m ∈ L, Occurs V p m) : Accurate C p (L.foldl Paint.step s) := by
  induction L generalizing s with
  | nil => exact h
  | cons m L ih =>
    exact ih (h.step g (ho _ (List.mem_cons_self ..))) fun i hi =>
      ho i (List.mem_cons_of_mem _ hi)

lemma run (g : General V) {L : List ℕ} (ho : ∀ m ∈ L, Occurs V p m) :
    ∃ C : Panel V, Accurate C p (Paint.run L) := by
  obtain ⟨C,h⟩ := seed g p L
  exact ⟨C,((h.pass g ho).pass g ho).pass g ho⟩

end RankCompetition.NR01.Odd.Nine.Signs
