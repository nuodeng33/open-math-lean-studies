module

public import TensorFrontiers.TR19.Model
public import TensorFrontiers.TR19.Grid.Rounding

/-!
# A coordinate perturbation bound

For factors in the unit interval in absolute value, a product changes by at
most the sum of coordinate errors. The contraction adds one such bound per
tensor entry, and squaring a unit contraction costs a factor of two.
-/

@[expose] public section

set_option autoImplicit false

namespace TensorFrontiers.TR19

variable {d : ℕ} (n : Fin d → ℕ)

/-- An explicit integer constant in the grid error estimate. -/
def gridConstant : ℕ := 2 * (∏ i, n i) * ((∏ i, n i) + 1 + ∑ i, (n i + 1))

namespace Grid

private theorem mul_gap {a b u v e f : ℝ} (ha : |a| ≤ 1) (hv : |v| ≤ 1)
    (h1 : |a - u| ≤ e) (h2 : |b - v| ≤ f) : |a * b - u * v| ≤ e + f := by
  calc
    |a * b - u * v| = |(a - u) * v + a * (b - v)| := by congr 1; ring
    _ ≤ |(a - u) * v| + |a * (b - v)| := abs_add_le _ _
    _ ≤ e + f := by
      rw [abs_mul, abs_mul]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hv).trans h1)
        ((mul_le_of_le_one_left (abs_nonneg _) ha).trans h2)

private theorem product_le {ι : Type} (s : Finset ι) {f : ι → ℝ} (h : ∀ i, |f i| ≤ 1) :
    |∏ i ∈ s, f i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => h i)

private theorem product_gap {ι : Type} (s : Finset ι) {f g e : ι → ℝ}
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) (h : ∀ i, |f i - g i| ≤ e i) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_gap (hf i) (product_le s hg) (h i) ih

private theorem contract_gap {T U : Tensor n} {x y : Inputs n}
    (hT : frobSq n T = 1)
    (hx : unitInputs n x) (hy : unitInputs n y) {e : ℝ} {f : Fin d → ℝ}
    (ht : ∀ a, |T a - U a| ≤ e) (hi : ∀ i j, |x i j - y i j| ≤ f i) :
    |contract n T x - contract n U y| ≤ Fintype.card (Index n) * (e + ∑ i, f i) := by
  unfold contract
  rw [← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have hx' (a : Index n) (i : Fin d) := abs_le_unit (hx i) (a i)
  have hy' (a : Index n) (i : Fin d) := abs_le_unit (hy i) (a i)
  have hterm (a : Index n) :
      |T a * (∏ i, x i (a i)) - U a * (∏ i, y i (a i))| ≤ e + ∑ i, f i :=
    mul_gap (abs_le_unit hT a) (product_le _ (hy' a)) (ht a)
      (product_gap _ (hx' a) (hy' a) (fun i => hi i (a i)))
  apply le_trans (Finset.sum_le_sum (fun a _ => hterm a))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_refl]

private theorem unit_contract {T : Tensor n} {x : Inputs n}
    (hT : frobSq n T = 1) (hx : unitInputs n x) : |contract n T x| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mp ((contract_sq_le_frobSq n T x hx).trans_eq hT)

theorem squared_error (K : ℕ) {T U : Tensor n} {x y : Inputs n}
    (hT : frobSq n T = 1) (hU : frobSq n U = 1)
    (hx : unitInputs n x) (hy : unitInputs n y)
    (ht : ∀ a, |T a - U a| ≤ ((Fintype.card (Index n) : ℝ) + 1) / K)
    (hi : ∀ i j, |x i j - y i j| ≤ ((n i : ℝ) + 1) / K) :
    |contract n T x ^ 2 - contract n U y ^ 2| ≤ (gridConstant n : ℝ) / K := by
  have h := contract_gap n hT hx hy ht hi
  rw [sq, sq]
  apply le_trans (mul_gap (unit_contract n hT hx) (unit_contract n hU hy) h h)
  rw [← two_mul, ← Finset.sum_div, ← add_div, ← mul_div_assoc, ← mul_div_assoc]
  unfold gridConstant Index
  push_cast
  simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, mul_assoc, le_refl]

end Grid

end TensorFrontiers.TR19
