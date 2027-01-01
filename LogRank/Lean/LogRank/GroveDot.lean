module

public import LogRank.GroveRemove

/-! Tensor correlations for arbitrary auxiliary inputs. -/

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


theorem tens_pair (p u : H → ℝ) (q v : J → ℝ) :
    tens p q ⬝ᵥ tens u v = (p ⬝ᵥ u) * (q ⬝ᵥ v) := by
  rw [dotProduct,dotProduct,dotProduct,Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  unfold tens
  ring

theorem product_unit (h : ∀ i ∈ U, en (x i) ≤ 1)
    {i : ℕ → X} (hi : Uses U m i) {u : J → ℝ} (hu : en u ≤ 1) :
    en (branch x i u m) ≤ 1 := by
  induction m with
  | zero => exact hu
  | succ m ih =>
    change tens (x (i m)) (branch x i u m) ⬝ᵥ tens (x (i m)) (branch x i u m) ≤ 1
    rw [tens_sq]
    exact (mul_le_of_le_one_left (Angle.nn _) (h _ (hi m (by omega)))).trans
      (ih (hi.prev Subset.rfl))

theorem product_dot {i j : ℕ → X} (hp : 0 ≤ η)
    (hh : ∀ l < m, |x (j l) ⬝ᵥ x (i l)| ≤ η)
    {u v : J → ℝ} (hu : en u ≤ 1) (hv : en v ≤ 1) :
    |branch x j v m ⬝ᵥ branch x i u m| ≤ η^m := by
  induction m with
  | zero =>
    rw [pow_zero]
    change |v ⬝ᵥ u| ≤ 1
    have he := (Angle.cs v u).trans (mul_le_mul hv hu (Angle.nn _) zero_le_one)
    nlinarith only [he,sq_abs (v ⬝ᵥ u)]
  | succ m ih =>
    change |tens (x (j m)) (branch x j v m) ⬝ᵥ tens (x (i m)) (branch x i u m)| ≤ _
    rw [tens_pair,abs_mul,pow_succ']
    exact mul_le_mul (hh _ (by omega)) (ih fun l hl => hh l (by omega)) (abs_nonneg _) hp

end LogRank.Grove
