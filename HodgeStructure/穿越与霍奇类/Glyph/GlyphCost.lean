import GlyphExact

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {M : List (I → ℤ)} {B H K : ℤ} {t : I → ℤ}

/-- Determinant slot counts and the common scale. -/
def cost (ρ : I → ℤ) (t : I → ℤ) := ∑ i, ρ i * |t i|
def Window (ρ : I → ℤ) (R K : ℤ) :=
  0 < R ∧ ∀ i, R ≤ ρ i ∧ K * (ρ i - R) ≤ R - 10

variable {ρ : I → ℤ} {R : ℤ}

theorem size_le_cost (h : Window ρ R K) (t : I → ℤ) :
    R * size t ≤ cost ρ t := by
  unfold cost size
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.2 i).1 (abs_nonneg _)

theorem excess (h : Window ρ R K) (t : I → ℤ) :
    K*(cost ρ t - R * size t) ≤ (R-10)*size t := by
  unfold cost size
  rw [mul_sum, ← sum_sub_distrib, mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [←sub_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.2 i).2 (abs_nonneg _)

theorem cost_lt_next (h : Window ρ R K) (hk : 0 < K) (ht : size t ≤ K) :
    cost ρ t < (size t + 1)*R := by
  have hx : K*(cost ρ t - R * size t) < K * R := by
    apply (excess h t).trans_lt
    by_cases hs : size t = 0
    · rw [hs,mul_zero]
      exact mul_pos hk h.1
    · have ht' := lt_of_le_of_ne (size_nonneg t) (Ne.symm hs)
      nlinarith [mul_le_mul_of_nonneg_right ht h.1.le]
  have hl := lt_of_mul_lt_mul_left hx hk.le
  linarith

theorem exactBudget (h : Window ρ R K) (hk : 0 < K)
    {B' : ℤ} (hb : B' ≤ K) (t : I → ℤ) :
    cost ρ t < (B'+1)*R ↔ size t ≤ B' := by
  constructor
  · intro hl
    have h' := (size_le_cost h t).trans_lt hl
    rw [mul_comm R] at h'
    have he := lt_of_mul_lt_mul_right h' h.1.le
    omega
  · intro ht
    exact (cost_lt_next h hk (ht.trans hb)).trans_le
      (mul_le_mul_of_nonneg_right (by omega) h.1.le)

theorem strictOrder (h : Window ρ R K) (hk : 0 < K)
    {u : I → ℤ} (ht : size t ≤ K) (hu : size t < size u) : cost ρ t < cost ρ u := by
  apply (cost_lt_next h hk ht).trans_le
  apply le_trans _ (size_le_cost h u)
  rw [mul_comm R]
  exact mul_le_mul_of_nonneg_right hu h.1.le

omit [Fintype I] in
theorem slotWindow (hp : 1 ≤ H) (hK : 0 < K)
    (hw : 2*B*K < H) (hm : digits M B) :
    Window (fun i => 6*weight H M i+4) (6*H^M.length+4) K := by
  constructor
  · have h : 0 < H := hp
    have : 0 < H ^ M.length := pow_pos h _
    linarith
  · intro i
    obtain ⟨hl,hu⟩ := bounds hp hK hw hm i
    dsimp
    constructor
    · linarith
    · nlinarith

end
end FiniteHodge
