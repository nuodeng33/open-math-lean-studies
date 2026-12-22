module

public import StructureCompetition.PencilSelection.Line

/-!
# A single real product direction survives small perturbations

The pivot readout is itself a product. Remove its exact linear
factor from the scalar eliminant. The limit after removal is the
positive sextic 16(1+x²)³. A coefficientwise bound controls the
entire real axis, including diverging positions.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology ThreeShared
open scoped Polynomial
noncomputable section

def sextic : ℝ[X] := 16*(1+X^2)^3

lemma power_bound (x : ℝ) {j : ℕ} (hj : j ≤ 6) : |x^j| ≤ (1+x^2)^3 := by
  rw [abs_pow]
  rcases le_total |x| 1 with h|h
  · exact (pow_le_one₀ (abs_nonneg x) h).trans
      (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))
  refine (pow_le_pow_right₀ h hj).trans ?_
  rw [show |x|^6 = (x^2)^3 by rw [← sq_abs x,← pow_mul]]
  exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) _

lemma evaluation_bound {p : ℝ[X]} (hd : p.natDegree ≤ 6)
    (hc : ∀ j ∈ Finset.range 7, |p.coeff j| ≤ 1) (x : ℝ) :
    |p.eval x| ≤ 7*(1+x^2)^3 := by
  rw [eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hs (j : ℕ) (hj : j ∈ Finset.range (p.natDegree+1)) :
      |p.coeff j*x^j| ≤ (1+x^2)^3 := by
    have he := Finset.mem_range.mp hj
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc j (Finset.mem_range.mpr (by omega)))).trans
      (power_bound _ (by omega))
  refine (Finset.sum_le_card_nsmul _ _ _ hs).trans ?_
  rw [Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show p.natDegree+1 ≤ 7 by omega))
    (by positivity)

lemma positive_sextic {p : ℝ[X]} (hd : p.natDegree ≤ 6)
    (hc : ∀ j ∈ Finset.range 7, |p.coeff j-sextic.coeff j| ≤ 1) (x : ℝ) :
    0 < p.eval x := by
  have hs : sextic.natDegree ≤ 6 := by unfold sextic; compute_degree!
  have he := evaluation_bound ((natDegree_sub_le _ _).trans (max_le hd hs))
    (fun j hj => by rw [coeff_sub]; exact hc j hj) x
  simp only [eval_sub,sextic,eval_mul,eval_pow,eval_add,eval_X,eval_one,eval_ofNat] at he
  have hp : 0 < (1+x^2)^3 := by positivity
  linarith [(abs_le.mp he).1]

theorem isolated {p : ℕ → ℝ[X]} (hs : Spread p (16*X*(1+X^2)^3) 7)
    (hz : ∀ᶠ n in atTop, (p n).eval 0 = 0) :
    ∀ᶠ n in atTop, ∀ x : ℝ, x ≠ 0 → (p n).eval x ≠ 0 := by
  have hm : CoeffLimit p (sextic*X) := by
    rw [show sextic*X = 16*X*(1+X^2)^3 by unfold sextic; ring]
    exact hs.limit
  have he : ∀ᶠ n in atTop, ∀ j ∈ Finset.range 7,
      |(p n).divX.coeff j-sextic.coeff j| ≤ 1 := by
    refine (eventually_all_finset _).mpr ?_
    intro j _
    have ht := hm (j+1)
    rw [coeff_mul_X] at ht
    have hv := (ht.sub (tendsto_const_nhds (x := sextic.coeff j))).abs
    rw [sub_self,abs_zero] at hv
    filter_upwards [hv.eventually_lt_const zero_lt_one] with n hn
    rw [coeff_divX]
    exact hn.le
  filter_upwards [hz,he] with n hn hc x hx
  have hq : (p n).divX.natDegree ≤ 6 := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    have hd := hs.bound n
    omega
  have hd := positive_sextic hq hc x
  have hg := congrArg (Polynomial.eval x) (divX_mul_X_add (p n))
  rw [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero,hn,add_zero] at hg
  rw [← hg]
  exact mul_ne_zero hd.ne' hx

end
end StructureCompetition.PencilSelection
