module

public import LogRank.PeriodRepeat

/-! Trace moments of sums of independent, centered, self-adjoint contractions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}


omit [Fintype A] in
theorem chain_short (M : A → Matrix J J ℝ) (hm : ∀ a, Contractive (M a))
    (w : Fin k → A) : Contractive (chain M w) := by
  induction k with
  | zero =>
    intro v
    simp [test,chain]
  | succ k ih =>
    intro v
    rw [chain,test,← Matrix.mulVec_mulVec]
    exact (hm _ _).trans (ih _ _)

theorem trace_bound {M : Matrix J J ℝ} (hm : Contractive M) :
    M.trace ≤ (Fintype.card J:ℝ) := by
  have hd (j : J) : M j j ≤ 1 := by
    have h := hm (Pi.single j 1)
    rw [test,Matrix.mulVec_single_one] at h
    have ht : M j j ^ 2 ≤ 1 := by
      apply le_trans (b := M.col j ⬝ᵥ M.col j)
      · rw [dotProduct,sq]
        exact single_le_sum (f := fun i => M.col j i * M.col j i)
          (fun _ _ => mul_self_nonneg _) (mem_univ j)
      simpa using h
    nlinarith only [ht]
  simpa only [Matrix.trace,Matrix.diag_apply,sum_const,card_univ,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := univ) fun j _ => hd j

theorem trace_total [Nonempty A] [Nonempty I] (M : I → Matrix J J ℝ)
    (hz : ∑ i, M i = 0) (hc : ∀ i, Contractive (M i)) (q : ℕ) :
    (∑ t : A → I, ((∑ a, M (t a))^(2*q)).trace) ≤
      (Fintype.card (A → I):ℝ) * ((Fintype.card A:ℝ)^q * (q:ℝ)^(2*q)) * Fintype.card J := by
  let F (w : Fin (2*q) → A) (t : A → I) := (chain (M ∘ t) w).trace
  have he (t : A → I) : ((∑ a, M (t a))^(2*q)).trace = ∑ w, F w t := by
    rw [← chain_sum (fun a => M (t a)),Matrix.trace_sum]
    rfl
  let W := univ.filter (fun w : Fin (2*q) → A => ¬lonely w)
  have h (w : Fin (2*q) → A) : ∑ t, F w t ≤ (Fintype.card (A → I):ℝ)*Fintype.card J := by
    have hh := sum_le_sum (s := univ) fun t =>
      fun _ => trace_bound (chain_short (M ∘ t) (fun a => hc (t a)) w)
    simpa only [sum_const,card_univ,nsmul_eq_mul] using hh
  have hu : (W.card:ℝ) ≤ (Fintype.card A:ℝ)^q * (q:ℝ)^(2*q) := by
    exact_mod_cast repeated_count A q
  simp_rw [he]
  rw [sum_comm]
  have hr : ∑ w, ∑ t, F w t = ∑ w ∈ W, ∑ t, F w t := by
    symm
    apply sum_subset (subset_univ _)
    intro w _ hw
    exact lone_trace M hz w (by simpa [W] using hw)
  rw [hr]
  apply le_trans (sum_le_sum (s := W) fun w _ => h w)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_comm (W.card:ℝ)]
  gcongr

end LogRank.Periods
