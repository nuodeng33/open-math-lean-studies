module

public import TensorFrontiers.TR19.Model
public import TensorFrontiers.TR19.Odd.Pencil

/-!
# Quadratic loss from rounding maximizing factors

Given unit vectors `u,v`, reflect `v` about the line of `u`. The sum of
the two possible replacements is `(2 - ‖u-v‖²) u`. Multilinearity and the
spectral bound control one replacement by twice the previous loss plus
the squared distance between the two factors. Induction applies this
estimate to a complete tuple.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Menu

open Pencil
open scoped Matrix

variable {d : ℕ} (n : Fin d → ℕ)

namespace Rounding

private theorem reflected {k : ℕ} (u v : Fin k → ℝ) (hu : vecSq u = 1) (hv : vecSq v = 1) :
    ∃ z : Fin k → ℝ, vecSq z = 1 ∧
      ∀ j, v j + z j + vecSq (u - v) * u j = 2 * u j := by
  refine ⟨(2 * (u ⬝ᵥ v)) • u - v, ?_, ?_⟩
  · rw [← dot_self]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dot_self, hu, hv]
    rw [dotProduct_comm v u]
    ring
  · intro j
    have he : vecSq (u - v) = 2 - 2 * (u ⬝ᵥ v) := by
      rw [← dot_self, sub_dotProduct, dotProduct_sub, dotProduct_sub, dot_self, dot_self,
        dotProduct_comm v u, hu, hv]
      ring
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he]
    ring

private theorem unit_update {x : Inputs n} (hx : unitInputs n x) (i : Fin d)
    {z : Fin (n i) → ℝ} (hz : vecSq z = 1) : unitInputs n (Function.update x i z) := by
  intro j
  by_cases hji : j = i
  · subst j
    rw [Function.update_self]
    exact hz
  · rw [Function.update_of_ne hji]
    exact hx j

private theorem factor (x : Inputs n) (i : Fin d) (u : Fin (n i) → ℝ) (a : Index n) :
    (∏ j, Function.update x i u j (a j)) =
      u (a i) * ∏ j ∈ Finset.univ.erase i, x j (a j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem replace_sum (T : Tensor n) (x : Inputs n) (i : Fin d)
    (u z : Fin (n i) → ℝ) (e : ℝ) (h : ∀ j, u j + z j + e * x i j = 2 * x i j) :
    contract n T (Function.update x i u) + contract n T (Function.update x i z) +
      e * contract n T x = 2 * contract n T x := by
  unfold contract
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [factor, factor, ← Finset.mul_prod_erase _ (fun j => x j (a j)) (Finset.mem_univ i)]
  linear_combination (T a * ∏ j ∈ Finset.univ.erase i, x j (a j)) * h (a i)

private theorem one_step (hn : ∀ i, 0 < n i) {T : Tensor n} (hT : frobSq n T = 1)
    {x : Inputs n} (hx : unitInputs n x) (i : Fin d) {v : Fin (n i) → ℝ} (hv : vecSq v = 1) :
    spectral n T - |contract n T (Function.update x i v)| ≤
      2 * (spectral n T - |contract n T x|) + vecSq (x i - v) := by
  obtain ⟨z,hz,hsum⟩ := reflected (x i) v (hx i) hv
  have h := replace_sum n T x i v z _ hsum
  let a := contract n T (Function.update x i v)
  let b := contract n T (Function.update x i z)
  let f := contract n T x
  let e := vecSq (x i - v)
  have he : 0 ≤ e := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hf : |f| ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mp ((contract_sq_le_frobSq n T x hx).trans_eq hT)
  have hb : |b| ≤ spectral n T := abs_contract_le_spectral n hn _ _ (unit_update n hx i hz)
  have hu : 2 * |f| ≤ |a| + spectral n T + e := by
    calc
      2 * |f| = |2 * f| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = |a + b + e * f| := congrArg abs h.symm
      _ ≤ |a + b| + |e * f| := abs_add_le _ _
      _ ≤ |a| + spectral n T + e := by
        rw [abs_mul, abs_of_nonneg he]
        exact add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl hb))
          (mul_le_of_le_one_right he hf)
  change spectral n T - |a| ≤ 2 * (spectral n T - |f|) + e
  linarith

private def mix (x y : Inputs n) (s : Finset (Fin d)) : Inputs n :=
  fun i => if i ∈ s then y i else x i

private theorem mix_unit {x y : Inputs n} (hx : unitInputs n x) (hy : unitInputs n y)
    (s : Finset (Fin d)) : unitInputs n (mix n x y s) := by
  intro i
  by_cases hi : i ∈ s
  · simpa [mix,hi] using hy i
  · simpa [mix,hi] using hx i

private theorem mixed_error (hn : ∀ i, 0 < n i) {T : Tensor n} (hT : frobSq n T = 1)
    {x y : Inputs n} (hx : unitInputs n x) (hy : unitInputs n y)
    (hm : |contract n T x| = spectral n T) (s : Finset (Fin d)) :
    2 * (spectral n T - |contract n T (mix n x y s)|) ≤
      2 ^ s.card * ∑ i ∈ s, vecSq (x i - y i) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : mix n x y ∅ = x := by ext; simp [mix]
    simp [he,hm]
  | @insert i s hi ih =>
    have hstep := one_step n hn hT (mix_unit n hx hy s) i (v := y i) (hy i)
    have he : mix n x y (insert i s) = Function.update (mix n x y s) i (y i) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [mix]
      · simp [mix,hji]
    have hei : mix n x y s i = x i := by simp [mix,hi]
    rw [hei] at hstep
    rw [he, Finset.card_insert_of_notMem hi, pow_succ, Finset.sum_insert hi]
    have hdist : 0 ≤ vecSq (x i - y i) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hpow : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ (by norm_num)
    nlinarith only [hstep, ih, mul_le_mul_of_nonneg_right hpow hdist]

/-- Quadratic loss in squared contraction for rounded maximizing inputs. -/
theorem error (hn : ∀ i, 0 < n i) {T : Tensor n} (hT : frobSq n T = 1)
    {x y : Inputs n} (hx : unitInputs n x) (hy : unitInputs n y)
    (hm : |contract n T x| = spectral n T) :
    spectral n T ^ 2 - contract n T y ^ 2 ≤ 2 ^ d * ∑ i, vecSq (x i - y i) := by
  have h := mixed_error n hn hT hx hy hm Finset.univ
  have he : mix n x y Finset.univ = y := by ext; simp [mix]
  rw [he, Finset.card_univ, Fintype.card_fin] at h
  have hle : spectral n T ≤ 1 := by simpa [hT] using spectral_le_frob n hn T
  have hly := abs_contract_le_spectral n hn T y hy
  apply le_trans _ h
  rw [← sq_abs (contract n T y)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hly)
    (sub_nonneg.mpr (show spectral n T + |contract n T y| ≤ 2 by linarith))]

end Rounding

end TensorFrontiers.TR19.Menu
