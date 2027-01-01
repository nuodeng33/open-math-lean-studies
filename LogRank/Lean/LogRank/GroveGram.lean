module

public import LogRank.CanopyDeck

/-! A frame bound for a finite list with small off-diagonal inner products. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grove

open Finset Real
open scoped Classical
open Matrix Moment Compression Canopy
variable {H J X Y Z I : Type} [Fintype H] [Fintype J] [Fintype Z]
  {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {η ε L c : ℝ}
  {s : Finset I} {v : I → H → ℝ} {m n k b r : ℕ}


theorem gram_pair {a : ℝ} {u : H → ℝ} (hu : en u ≤ 1) (ha : 0 ≤ a)
    {v : H → ℝ} {i j : I} (hp : i ≠ j → |u ⬝ᵥ v| ≤ a)
    (hs : i = j → u = v) (d : I → ℝ) :
    ((d i) • u) ⬝ᵥ ((d j) • v) ≤
      (if i = j then (d j)^2 else 0) + a * ((d i)^2 + (d j)^2) / 2 := by
  rw [smul_dotProduct, dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc]
  by_cases he : i = j
  · subst j
    rw [← hs rfl,ite_eq_left rfl,← sq]
    exact (mul_le_of_le_one_right (sq_nonneg _) hu).trans
      (le_add_of_nonneg_right (by positivity))
  rw [ite_eq_right he,zero_add]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_left (hp he) (by positivity)).trans
  have h : 2*(|d i| * |d j|) ≤ (d i)^2 + (d j)^2 := by
    nlinarith only [sq_nonneg (|d i| - |d j|),sq_abs (d i),sq_abs (d j)]
  linarith only [mul_le_mul_of_nonneg_left h ha]

theorem gram (h : ∀ i ∈ s, en (v i) ≤ 1) (ha : 0 ≤ η)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → |v i ⬝ᵥ v j| ≤ η) (d : I → ℝ) :
    en (∑ i ∈ s, d i • v i) ≤ (1 + (s.card:ℝ)*η) * ∑ i ∈ s, (d i)^2 := by
  let w := fun i j => (if i = j then (d j)^2 else 0) + η * ((d i)^2 + (d j)^2) / 2
  have hw (i : I) (hi : i ∈ s) : ∑ j ∈ s, w i j =
      (d i)^2 + η * ((s.card:ℝ) * (d i)^2 + ∑ j ∈ s, (d j)^2) / 2 := by
    unfold w
    rw [sum_add_distrib,sum_ite_eq _ i (fun j => (d j)^2),ite_eq_left hi,← sum_div,
      ← Finset.mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [en,sum_dotProduct]
  refine (sum_le_sum (s := s) (g := fun i => ∑ j ∈ s, w i j) ?_).trans_eq ?_
  · intro i hi
    rw [dotProduct_sum]
    exact sum_le_sum fun j hj => gram_pair (h i hi) ha (hp i hi j hj)
      (fun he => congrArg v he) d
  rw [sum_congr rfl hw,sum_add_distrib,← sum_div,← Finset.mul_sum,
    sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
  ring

end LogRank.Grove
