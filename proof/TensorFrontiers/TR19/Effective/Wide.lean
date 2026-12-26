module

public import TensorFrontiers.TR19.Model
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# The exact branch for a sufficiently large final dimension

Every fiber parallel to the final axis has norm at most the spectral norm.
When the last axis can accommodate all fibers, assigning each fiber its own
standard basis vector attains the resulting bound. The empty product gives
the single-vector case.
-/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19.Effective

namespace Wide

variable {d : ℕ} (n : Fin (d + 1) → ℕ)

private abbrev Head := Index (fun i : Fin d => n i.castSucc)
private abbrev Last := Fin (n (Fin.last d))

private def row (T : Tensor n) (a : Head n) (j : Last n) : ℝ :=
  T (Fin.snoc (α := fun i => Fin (n i)) a j)

private theorem card : Fintype.card (Head n) = ∏ i : Fin d, n i.castSucc := by
  simp [Head, Index, Fintype.card_pi]

private theorem frob_rows (T : Tensor n) :
    frobSq n T = ∑ a : Head n, ∑ j : Last n, row n T a j ^ 2 := by
  unfold frobSq
  rw [← (Fin.snocEquiv (fun i => Fin (n i))).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private def weight (x : Inputs n) (a : Head n) : ℝ := ∏ i : Fin d, x i.castSucc (a i)

private theorem contract_rows (T : Tensor n) (x : Inputs n) :
    contract n T x = ∑ a : Head n, ∑ j : Last n,
      row n T a j * (weight n x a * x (Fin.last d) j) := by
  unfold contract
  rw [← (Fin.snocEquiv (fun i => Fin (n i))).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, row, weight]

private def testInput (a : Head n) (y : Last n → ℝ) : Inputs n :=
  Fin.snoc (α := fun i => Fin (n i) → ℝ) (fun i => Pi.single (a i) 1) y

private theorem test_unit (a : Head n) {y : Last n → ℝ} (hy : ∑ j, y j ^ 2 = 1) :
    unitInputs n (testInput n a y) := by
  intro i
  cases i using Fin.lastCases <;> simp [testInput, hy, Pi.single_apply]

private theorem test_eval (T : Tensor n) (a : Head n) (y : Last n → ℝ) :
    contract n T (testInput n a y) = ∑ j, row n T a j * y j := by
  rw [contract_rows, Fintype.sum_eq_single a]
  · simp [weight, testInput]
  intro b hba
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hba
  have hz : weight n (testInput n a y) b = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [testInput, hi])
  simp [hz]

private theorem row_bound (hn : ∀ i, 0 < n i) (T : Tensor n) (a : Head n) :
    (∑ j, row n T a j ^ 2) ≤ spectral n T ^ 2 := by
  let s := ∑ j, row n T a j ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hs.eq_or_lt with he | hp
  · exact he.ge.trans (sq_nonneg _)
  let y := fun j => row n T a j / Real.sqrt s
  have hy : ∑ j, y j ^ 2 = 1 := by
    simp only [y, div_pow, Real.sq_sqrt hp.le, ← Finset.sum_div]
    exact div_self hp.ne'
  have hh := abs_contract_le_spectral n hn T _ (test_unit n a hy)
  have hnorm : contract n T (testInput n a y) = Real.sqrt s := by
    rw [test_eval]
    simp only [y, ← mul_div_assoc, ← sq, ← Finset.sum_div]
    exact (div_eq_iff (Real.sqrt_pos.mpr hp).ne').mpr
      (by rw [← sq, Real.sq_sqrt hp.le])
  rw [hnorm, abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  exact (Real.sqrt_le_iff.mp hh).2

private theorem lower (hn : ∀ i, 0 < n i) :
    1 / Real.sqrt ((∏ i : Fin d, n i.castSucc : ℕ) : ℝ) ≤ tau n := by
  have hp : 0 < ((∏ i : Fin d, n i.castSucc : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun i _ => hn i.castSucc)
  obtain ⟨T, ht, he⟩ := tau_attained n hn
  have hl : 1 ≤ ((∏ i : Fin d, n i.castSucc : ℕ) : ℝ) * tau n ^ 2 := by
    calc
      1 = ∑ a : Head n, ∑ j : Last n, row n T a j ^ 2 := ht.symm.trans (frob_rows n T)
      _ ≤ ∑ _ : Head n, spectral n T ^ 2 := Finset.sum_le_sum fun a _ => row_bound n hn T a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul, he]
  have hs := Real.sqrt_pos.mpr hp
  apply (div_le_iff₀ hs).mpr
  apply (sq_le_sq₀ zero_le_one (mul_nonneg (tau_pos n hn).le hs.le)).mp
  rw [one_pow, mul_pow, Real.sq_sqrt hp.le, mul_comm]
  exact hl

private def indicator (e : Head n ↪ Last n) : Tensor n :=
  fun a => if a (Fin.last d) = e (fun i => a i.castSucc) then 1 else 0

private theorem indicator_row (e : Head n ↪ Last n) (a : Head n) (j : Last n) :
    row n (indicator n e) a j = if j = e a then 1 else 0 := by
  simp [row, indicator]

private theorem indicator_frob (e : Head n ↪ Last n) :
    frobSq n (indicator n e) = ((∏ i : Fin d, n i.castSucc : ℕ) : ℝ) := by
  rw [frob_rows]
  simp [indicator_row]

private theorem indicator_bound (hn : ∀ i, 0 < n i) (e : Head n ↪ Last n) :
    spectral n (indicator n e) ≤ 1 := by
  obtain ⟨x, hx, he⟩ := spectral_attained n hn (indicator n e)
  have hhead : ∑ a, weight n x a ^ 2 = 1 :=
    unit_rankOne (fun i : Fin d => n i.castSucc) (fun i => x i.castSucc) (fun i => hx i.castSucc)
  have hlast : ∑ a, x (Fin.last d) (e a) ^ 2 ≤ 1 := by
    calc
      _ = ∑ j ∈ Finset.univ.image e, x (Fin.last d) j ^ 2 := by
        rw [Finset.sum_image e.injective.injOn]
      _ ≤ ∑ j, x (Fin.last d) j ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = 1 := hx _
  have hv : contract n (indicator n e) x = ∑ a, weight n x a * x (Fin.last d) (e a) := by
    rw [contract_rows]
    simp [indicator_row]
  rw [← he, hv, ← sq_le_one_iff_abs_le_one]
  calc
    _ ≤ (∑ a, weight n x a ^ 2) * ∑ a, x (Fin.last d) (e a) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ ≤ 1 := by rw [hhead, one_mul]; exact hlast

end Wide

/-- A last mode at least as large as the product of the earlier dimensions
gives the sharp constant by a single product and a square root. -/
theorem wide {d : ℕ} (n : Fin (d+1) → ℕ) (hn : ∀ i, 0 < n i)
    (hw : (∏ i : Fin d, n i.castSucc) ≤ n (Fin.last d)) :
    tau n = 1 / Real.sqrt ((∏ i : Fin d, n i.castSucc : ℕ) : ℝ) := by
  refine le_antisymm ?_ (Wide.lower n hn)
  have hc : Fintype.card (Wide.Head n) ≤ Fintype.card (Wide.Last n) := by
    rw [Wide.card, Fintype.card_fin]
    exact hw
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have hp : 0 < ((∏ i : Fin d, n i.castSucc : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun i _ => hn i.castSucc)
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mpr
  have ht := (tau_isGreatest n hn).1 (Wide.indicator n e)
  rw [Wide.indicator_frob] at ht
  exact ht.trans (Wide.indicator_bound n hn e)

end TensorFrontiers.TR19.Effective
