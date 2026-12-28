import LetterStep

open LogRank LogRank.Jet LogRank.Compression Matrix Finset
open scoped Classical
noncomputable section
namespace LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d m n : ℕ} {δ a b : ℝ}

/-- Squared norm of all the powers 1 through n of the scalar t. -/
def powers (t : ℝ) (n : ℕ) := ∑ i ∈ range n, (t^(i+1))^2

def total (z : X → Z → ℝ) (c : X → ℝ) (t : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, (t^(i+1))^2 * layer z c (i+1)

theorem powers_pos {t : ℝ} (ht : 0 < t) (hn : 0 < n) : 0 < powers t n := by
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨0,mem_range.mpr hn, by simpa using sq_pos_of_pos ht⟩

theorem compare_layers {z : X → Z → ℝ} (h : step z δ) (c : X → ℝ)
    {i j : ℕ} (hij : i ≤ j) :
    layer z c (i+1) * (δ^(j+1))^2 ≤ layer z c (j+1) * (δ^(i+1))^2 := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [pow_succ δ (j+1), mul_pow, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ih (sq_nonneg δ)).trans ?_
    rw [mul_right_comm, mul_comm _ (δ^2)]
    exact mul_le_mul_of_nonneg_right (propagate h c j) (sq_nonneg _)

theorem compare_scales (ha : 0 ≤ a) (hab : a ≤ b) {i j : ℕ} (hij : i ≤ j) :
    (a^(j+1))^2 * (b^(i+1))^2 ≤ (a^(i+1))^2 * (b^(j+1))^2 := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [pow_succ a (j+1),pow_succ b (j+1),mul_pow,mul_pow,mul_right_comm,← mul_assoc]
    exact mul_le_mul ih (pow_le_pow_left₀ ha hab _) (sq_nonneg _) (by positivity)

theorem same_length {z : X → Z → ℝ} (h : step z δ) (c : X → ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    total z c a k * powers (b*δ) k ≤ powers (a*δ) k * total z c b k := by
  let A := fun i j : ℕ => (a^(i+1))^2 * layer z c (i+1) * ((b*δ)^(j+1))^2
  let B := fun i j : ℕ => ((a*δ)^(i+1))^2 * ((b^(j+1))^2 * layer z c (j+1))
  have ht (i j : ℕ) (hij : i ≤ j) : A i j + A j i ≤ B i j + B j i := by
    have he := mul_nonneg (sub_nonneg.mpr (compare_scales ha hab hij))
      (sub_nonneg.mpr (compare_layers h c hij))
    simp only [A,B, mul_pow]
    linarith only [he]
  have hg : (∑ i ∈ range k, ∑ j ∈ range k, (A i j + A j i)) ≤
      ∑ i ∈ range k, ∑ j ∈ range k, (B i j + B j i) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rcases le_total i j with he|he
    · exact ht i j he
    · rw [add_comm,add_comm (B i j)]
      exact ht j i he
  simp only [Finset.sum_add_distrib] at hg
  have hh (f : ℕ → ℕ → ℝ) : (∑ i ∈ range k, ∑ j ∈ range k, f j i) =
      ∑ i ∈ range k, ∑ j ∈ range k, f i j := Finset.sum_comm
  rw [hh A,hh B] at hg
  unfold total powers
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  change (∑ i ∈ range k, ∑ j ∈ range k, A i j) ≤
     ∑ i ∈ range k, ∑ j ∈ range k, B i j
  linarith only [hg]

theorem ratio {z : X → Z → ℝ} (h : step z δ) (c : X → ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) :
    total z c a k * powers (b*δ) n ≤ powers (a*δ) k * total z c b n := by
  induction n, hkn using Nat.le_induction with
  | base => exact same_length h c ha hab k
  | succ n hkn ih =>
    have h1 : powers (b*δ) (n+1) = powers (b*δ) n + ((b*δ)^(n+1))^2 := sum_range_succ _ _
    have h2 : total z c b (n+1) = total z c b n + (b^(n+1))^2 * layer z c (n+1) :=
      sum_range_succ _ _
    rw [h1,h2,mul_add,mul_add]
    refine add_le_add ih ?_
    unfold total powers
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hil := (mem_range.mp hi).le.trans hkn
    have hlow := compare_layers h c hil
    have fwd := mul_le_mul_of_nonneg_left hlow (mul_nonneg (sq_nonneg (a^(i+1))) (sq_nonneg (b^(n+1))))
    simp only [mul_pow]
    linarith only [fwd]

end LetterCost
end
