module

public import RankCompetition.NR01.TransferOddCubes

/-! The sign ambiguity in the sum is excluded because the
negative of an allowed cosine is never another allowed cosine
when the order is odd. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real

namespace RankCompetition.NR01.Transfer.OddPower.Triple

variable {P Q : Triple} {c : ℝ} {n : ℕ}

lemma root (P : Triple) : P.atLeft P.a = 0 := by simp [atLeft]

theorem match_first (hn : Odd n) (h₃ : Nat.Coprime 3 n) (hc : EntryCos n c) (hc' : c ≠ 0)
    (hp : made n P) (hq : made n Q) (hl : P.atLeft c = Q.atLeft c)
    (hr : P.atRight c = Q.atRight c) (hne : P.atLeft c ≠ 0) :
    P.a = Q.a ∨ P.a = Q.b ∨ P.a = Q.d := by
  obtain ⟨hb,hm⟩ := coefficients hc' hl hr
  have hs := sum_squared hn h₃ hc hc' hp hq hl hr hne
  have ha : P.A = Q.A := by
    by_contra h
    have hu : Q.A = -P.A := by
      have ht : (P.A-Q.A)*(P.A+Q.A) = 0 := by linear_combination hs
      exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr h))
    have hx : P.A ≠ 0 := by intro e;rw [e,neg_zero] at hu;exact h (e.trans hu.symm)
    have hv := equal_norm hn hp hq hb
    unfold norm at hv
    rw [hu] at hv
    have hd : Q.D = -P.D := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hx)
      linear_combination hv
    apply hq.right_ne hp.1 hn
    rw [← P.root,right_eq,left_eq,hb,mix,mix,hu,hd]
    ring
  have hd : P.D = Q.D := by
    unfold mix at hm
    rw [ha] at hm
    exact add_right_cancel hm
  have hz : Q.atLeft P.a = 0 := by
    rw [← P.root,left_eq,left_eq,hb,mix,mix,ha,hd]
  simpa only [atLeft,mul_eq_zero,sub_eq_zero,or_assoc] using hz

end RankCompetition.NR01.Transfer.OddPower.Triple
