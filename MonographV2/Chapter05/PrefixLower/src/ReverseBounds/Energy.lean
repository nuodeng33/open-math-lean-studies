module

public import ReverseBounds.Count

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open MeasureTheory Set

variable {d M n c b z : ℕ} {D : Finset ℕ} {f : ℕ → ℝ → ℝ}

/-- The quadratic penalty for the lost mass controls all omitted
pivots at or below M. Pivots beyond M are unrestricted. -/
def penalty (d : ℕ) (N mass : ℝ) := (max (N - mass - d) 0)^2 / 2

lemma penalty_step {N mass : ℝ} (le : N ≤ n) (hp : 0 ≤ mass)
    (pay : n+2 ≤ c+d) : penalty d (N+1) mass ≤ penalty d N mass + c + 1 := by
  have hc : max (N-mass-d) 0 ≤ (c:ℝ) := by
    have h : (n:ℝ)+2 ≤ c+d := by exact_mod_cast pay
    exact max_le (by linarith) (by positivity)
  have he : max (N+1-mass-d) 0 ≤ max (N-mass-d) 0 + 1 := by
    apply max_le
    · linarith [le_max_left (N-mass-d) (0:ℝ)]
    linarith [le_max_right (N-mass-d) (0:ℝ)]
  have hs := pow_le_pow_left₀ (le_max_right _ _) he 2
  unfold penalty
  linarith only [hs,hc]

theorem Ledger.energy (h : Ledger b D n c) (M : ℕ) (hd : 0 < d) :
    ∃ f, Histogram d M D f ∧
      power (total D f) + penalty d (count M D) (area (total D f)) ≤ (c:ℝ)+n := by
  induction h with
  | start =>
    refine ⟨_,Histogram.blank M d,?_⟩
    simp [total,power,penalty,area,count_start]
  | @step D n c a z old fresh top _ ih =>
    obtain ⟨f,hf,hc⟩ := ih
    have pos := old.fresh fresh
    have he := count_insert M fresh pos
    push_cast
    by_cases le : z ≤ M
    · rw [ite_eq_left le] at he
      rcases le_or_gt (a+d) z with high|low
      · obtain ⟨q,hq,h₁,h₂⟩ := hf.add_piece hd fresh pos high top le
        refine ⟨q,hq,?_⟩
        rw [he,h₁,Nat.cast_add,Nat.cast_one,penalty,
          show (count M D:ℝ)+1-(1+area (total D f)) =
            count M D - area (total D f) by ring]
        unfold penalty at hc
        linarith only [h₂,hc]
      obtain ⟨q,hq,et⟩ := hf.extend (g := 0) fresh pos (Or.inl rfl) (fun _ _ => rfl)
      simp only [Pi.zero_apply,zero_add] at et
      refine ⟨q,hq,?_⟩
      rw [et,he,Nat.cast_add,Nat.cast_one]
      have hpay := cheap_bound D hd low
      rw [old.card] at hpay
      have hs := penalty_step (N := count M D)
        (by exact_mod_cast old.count_le M) hf.mass_nonneg hpay
      linarith only [hs,hc]
    obtain ⟨q,hq,et⟩ := hf.extend (g := 0) fresh pos (Or.inl rfl) (fun _ _ => rfl)
    simp only [Pi.zero_apply,zero_add] at et
    refine ⟨q,hq,?_⟩
    rw [et,he,ite_eq_right le,Nat.add_zero]
    linarith only [hc,Nat.cast_nonneg (α := ℝ) (cost D a z)]

theorem Ledger.dual (h : Ledger b D n c) (hd : 0 < d) (le : d ≤ M) {u : ℝ} (hu : 0 ≤ u) :
    2*u*((count M D:ℝ)-d) ≤ (c:ℝ)+n+u^2*(level M-level d+2) := by
  obtain ⟨f,hf,hs⟩ := h.energy M hd
  have he := hf.dual hd.ne' le u
  let q := (count M D:ℝ) - area (total D f) - d
  have lin := mul_le_mul_of_nonneg_left (le_max_left q 0) hu
  have sq := sq_nonneg (max q 0 - 2*u)
  change power (total D f) + (max q 0)^2/2 ≤ (c:ℝ)+n at hs
  unfold q at hs lin sq
  linarith only [hs,lin,sq,he]

end
end MultiplicationBudget.ReverseBounds
