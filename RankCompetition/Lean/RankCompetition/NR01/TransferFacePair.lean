module

public import RankCompetition.NR01.TransferLocalCost

/-! The local two-ray test follows from an actual fourth vertex
in each coordinate quadrilateral, provided its outer edges start
at unit projections. This test needs no global product structure. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Slice

namespace LocalRays

variable {n r : ℕ} [NeZero n] {p : Pair n r} {x : LiftVertices p} (R : LocalRays p x)

def Fourth (i j : Fin r) :=
  ∃ y : LiftVertices p, y.val i ≠ 0 ∧ y.val j ≠ 0 ∧ y.val (R.drop i) = 0 ∧
    y.val (R.drop j) = 0 ∧ ∀ k, x.val k = 0 → k ≠ i → k ≠ j → y.val k = 0

lemma inactive_zero {k} (hk : x.val k ≠ 0) (i) :
    R.rate i k = 0 ∧ R.a k = 0 ∧ R.b k = 0 := by
  simp [rate,a,b,R.inactive k hk,coordA,coordB]

lemma pair_sum (y : LiftVertices p) {i j} (hne : i ≠ j)
    (hy : ∀ k, x.val k = 0 → k ≠ i → k ≠ j → y.val k = 0)
    (f : Fin r → ℝ) (hf : ∀ k, x.val k ≠ 0 → f k = 0) :
    ∑ k, f k * R.weight y k = f i * R.weight y i + f j * R.weight y j := by
  have he : (∑ k ∈ ({i,j} : Finset (Fin r)), f k * R.weight y k) =
      f i * R.weight y i + f j * R.weight y j := by rw [sum_pair hne]
  rw [← he]
  symm
  apply sum_subset (subset_univ _)
  intro k _ he
  have h : k ≠ i ∧ k ≠ j := by simpa using he
  by_cases hk : x.val k = 0
  · rw [weight,hy k hk h.1 h.2,zero_div,mul_zero]
  rw [hf k hk,zero_mul]

lemma fourth_cost (hn : 3 ≤ n) (hx : deficit p x = 0)
    {i j} (hne : i ≠ j) (hi : deficit p (R.next i) = 0) (hj : deficit p (R.next j) = 0)
    (h : R.Fourth i j) : 0 ≤ R.cost i j := by
  obtain ⟨y,hy₁,hy₂,hd₁,hd₂,hy⟩ := h
  have h₁ := R.pair_sum y hne hy R.a (fun k hk => (R.inactive_zero hk i).2.1)
  have h₂ := R.pair_sum y hne hy R.b (fun k hk => (R.inactive_zero hk i).2.2)
  have h₃ := R.pair_sum y hne hy (R.rate i) (fun k hk => (R.inactive_zero hk i).1)
  have h₄ := R.pair_sum y hne hy (R.rate j) (fun k hk => (R.inactive_zero hk j).1)
  rw [R.sum_a] at h₁
  rw [R.sum_b] at h₂
  rw [R.sum_rate,hd₁,sub_zero,div_self (R.starts i).ne'] at h₃
  rw [R.sum_rate,hd₂,sub_zero,div_self (R.starts j).ne'] at h₄
  have h₅ := (R.cost_diag hx i).trans hi
  have h₆ := (R.cost_diag hx j).trans hj
  have he : 2 * R.cost i j * R.weight y i * R.weight y j = deficit p y := by
    rw [← coord_deficit hx,h₁,h₂]
    unfold cost Quadratic.interaction at h₅ h₆ ⊢
    linear_combination -2*R.a i * R.weight y i * h₃ -
      2*R.a j * R.weight y j * h₄ - R.weight y i ^ 2 * h₅ - R.weight y j ^ 2 * h₆
  have hh := deficit_nonneg hn p y
  rw [← he] at hh
  have hp : 0 < R.weight y i := div_pos ((y.property.1.2 i).lt_of_ne hy₁.symm) (R.scale_pos i)
  have hq : 0 < R.weight y j := div_pos ((y.property.1.2 j).lt_of_ne hy₂.symm) (R.scale_pos j)
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left hh hq) hp) (by norm_num : (0:ℝ) < 2)

theorem lower_fourth (hn : 3 ≤ n) (hx : deficit p x = 0)
    (hu : ∀ i, deficit p (R.next i) = 0)
    (hf : ∀ i j, x.val i = 0 → x.val j = 0 → R.drop i ≠ R.drop j → R.Fourth i j) :
    prediction n ≤ r := by
  apply R.lower hn hx
  intro i j hi hj he
  exact R.fourth_cost hn hx (fun e => he (congrArg _ e)) (hu i) (hu j) (hf i j hi hj he)

end LocalRays
end RankCompetition.NR01.Transfer
