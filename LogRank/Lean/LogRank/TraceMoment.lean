module

public import LogRank.DeficitCap

/-! A trace test on a square matrix with no positivity or symmetry
restrictions. The second variable indexes columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset Matrix
variable {X : Type} [Fintype X]

theorem trace_bound (M : Matrix X X ℝ) :
    (∑ x, M x x)^2 ≤ (M.rank:ℝ)*∑ j, ∑ i, M i j ^ 2 := by
  obtain ⟨P,he,hp⟩ := OrthogonalBound.make M
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset (X × X))
    (fun z => P z.1 z.2) (fun z => M z.2 z.1)
  simp only [Fintype.sum_prod_type,hp] at hc
  have hm : ∀ x, (∑ j, P x j*M j x) = M x x := by
    intro x
    rw [← Matrix.mul_apply,he]
  simpa only [hm] using hc

theorem force [Nonempty X] (M : Matrix X X ℝ) {u v : ℝ} (hu : 0 ≤ u)
    (hd : ∀ x, u ≤ M x x)
    (hh : ∀ j, (∑ i, M i j ^ 2) ≤ Fintype.card X*v) :
    u^2 ≤ M.rank*v := by
  let N := (Fintype.card X:ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hs : N*u ≤ ∑ x, M x x := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => hd i)
  have ht : (∑ j, ∑ i, M i j ^ 2) ≤ N*(N*v) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun j _ => hh j)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N^2 by positivity)
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (mul_nonneg hn.le hu) hs 2).trans
  exact ((trace_bound M).trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))).trans_eq
    (by ring)

end LogRank.Correlation
