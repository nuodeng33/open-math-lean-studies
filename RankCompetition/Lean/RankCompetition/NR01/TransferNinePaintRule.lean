module

public import RankCompetition.NR01.TransferNinePaint
public import RankCompetition.NR01.TransferNineNarrow

/-! The two bit sets track positive and negative minors
for the relabeled subspace. The first recorded minor is
positive by the choice of residual coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice RankCompetition.NR01.Gale.Flag
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine.Signs

variable {V : Submodule ℝ E} {p : Equiv.Perm Label} {C : Panel V}
    {s : Paint} {q : Quad}

structure Accurate (C : Panel V) (p : Equiv.Perm Label) (s : Paint) : Prop where
  pos : ∀ i j k, s.P i j k = true → 0 < minor C p i j k
  neg : ∀ i j k, s.N i j k = true → minor C p i j k < 0

lemma seed (g : General V) (p : Equiv.Perm Label) (L : List ℕ) :
    ∃ C : Panel V, Accurate C p (Paint.start L) := by
  unfold Paint.start
  dsimp only
  split
  · rename_i h
    obtain ⟨C,hC⟩ := normalized g p h.2.1 h.2.2
    refine ⟨C,⟨?_,?_⟩⟩
    · intro i j k hi
      rw [Paint.P,Nat.testBit_two_pow,decide_eq_true_eq] at hi
      obtain ⟨h₁,h₂,h₃⟩ := tag_eq hi
      rw [← h₁,← h₂,← h₃]
      exact hC
    intro i j k hi
    simp [Paint.N] at hi
  obtain ⟨C,_⟩ := normalized g p (by decide : (0:Label)<1) (by decide : (1:Label)<2)
  refine ⟨C,⟨?_,?_⟩⟩
  · intro i j k hi
    simp [Paint.P] at hi
  intro i j k hi
  simp [Paint.N] at hi

lemma extend_sign {x : ℕ} {r : ℝ → Prop} (h : ∀ i j k, x.testBit (tag i j k) = true →
    r (minor C p i j k)) {a b c d e f : Label}
    (h₁ : r (minor C p a b c)) (h₂ : r (minor C p d e f)) :
    ∀ i j k, (Paint.rise x a b c d e f).testBit (tag i j k) = true →
      r (minor C p i j k) := by
  intro i j k hi
  simp only [Paint.rise,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hi
  rcases hi with (hi|hi)|hi
  · exact h _ _ _ hi
  · obtain ⟨rfl,rfl,rfl⟩ := tag_eq hi
    exact h₁
  obtain ⟨rfl,rfl,rfl⟩ := tag_eq hi
  exact h₂

lemma Accurate.fore (h : Accurate C p s) (hq : q.good) (hs : s.forward q = true) :
    ∃ i, 0 < vector C p q i := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := components C p q hq
  simp only [Paint.forward,Bool.or_eq_true] at hs
  rcases hs with ((hs|hs)|hs)|hs
  · exact ⟨p.symm q.a,by rw [h₁];exact h.pos _ _ _ hs⟩
  · exact ⟨p.symm q.b,by rw [h₂,neg_pos];exact h.neg _ _ _ hs⟩
  · exact ⟨p.symm q.c,by rw [h₃];exact h.pos _ _ _ hs⟩
  exact ⟨p.symm q.d,by rw [h₄,neg_pos];exact h.neg _ _ _ hs⟩

lemma Accurate.back (h : Accurate C p s) (hq : q.good) (hs : s.backward q = true) :
    ∃ i, vector C p q i < 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := components C p q hq
  simp only [Paint.backward,Bool.or_eq_true] at hs
  rcases hs with ((hs|hs)|hs)|hs
  · exact ⟨p.symm q.a,by rw [h₁];exact h.neg _ _ _ hs⟩
  · exact ⟨p.symm q.b,by rw [h₂,neg_neg_iff_pos];exact h.pos _ _ _ hs⟩
  · exact ⟨p.symm q.c,by rw [h₃];exact h.neg _ _ _ hs⟩
  exact ⟨p.symm q.d,by rw [h₄,neg_neg_iff_pos];exact h.pos _ _ _ hs⟩

end RankCompetition.NR01.Odd.Nine.Signs
