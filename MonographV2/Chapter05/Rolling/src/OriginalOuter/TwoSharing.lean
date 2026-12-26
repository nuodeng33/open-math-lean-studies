module

public import OriginalOuter.WeightedAtom
public import FourierSharing.Shared
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace MultiplicationBudget.OriginalOuter
open Finset FourierSharing
noncomputable section

lemma amplify_exp {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1) (q : ℕ) :
    ((1+x)/2)^(8*q) ≤ x^(2*q)+Real.exp (-(q:ℝ)) := by
  by_cases h : 1/2 ≤ x
  · apply le_add_of_le_of_nonneg _ (Real.exp_nonneg _)
    rw [show 8*q = 4*(2*q) by omega,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (high h ht) _
  apply le_add_of_nonneg_of_le (by positivity)
  rw [pow_mul,show -(q:ℝ) = (-1:ℝ)*(q:ℝ) by ring,Real.exp_mul_natCast]
  apply pow_le_pow_left₀ (by positivity)
  have hh : ((3/4:ℝ)^8) ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    rw [← one_div]
    apply (le_div_iff₀ (Real.exp_pos 1)).mpr
    linarith [Real.exp_one_lt_three]
  exact (pow_le_pow_left₀ (by positivity) (by linarith : (1+x)/2 ≤ 3/4) 8).trans hh

theorem shared_exp {ι : Type} (U : Finset ι) (w : ι → ℝ) (v : ι → ℂ) (z : ℂ) (q : ℕ)
    (hw : ∀ i ∈ U, 0 ≤ w i) (hm : ∑ i ∈ U, w i = 1)
    (hv : ∀ i ∈ U, ‖v i‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    (∏ i ∈ U, ‖mixed (v i) z‖^(16*(q:ℝ)*w i)) ≤
      ‖weighted U w v‖^(2*q)+Real.exp (-(q:ℝ)) := by
  have am := Real.geom_mean_le_arith_mean_weighted U w
    (fun i => ‖mixed (v i) z‖^2) hw hm (fun _ _ => sq_nonneg _)
  have h := am.trans (mean_square hw hm hv hz)
  simp_rw [fun i => combine_power ‖mixed (v i) z‖ (w i) (norm_nonneg _) q,Finset.prod_pow]
  exact (pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => by positivity)) h _).trans
    (amplify_exp (norm_nonneg _) (disk_sum hw hm hv) q)

/-- Apply original (2) twice with two distinct actual probability mixtures.
Both retained products are bounded by one, so errors add, not multiply. -/
theorem two_shared {ι : Type} (U : Finset ι) (a b h : ι → ℝ) (v : ι → ℂ) (z : ℂ) (q₀ q₁ : ℕ)
    (ha : ∀ i ∈ U, 0 ≤ a i) (ha1 : ∑ i ∈ U, a i = 1)
    (hb : ∀ i ∈ U, 0 ≤ b i) (hb1 : ∑ i ∈ U, b i = 1)
    (hv : ∀ i ∈ U, ‖v i‖ ≤ 1) (hz : ‖z‖ ≤ 1) (hq : q₀ ≤ q₁)
    (fit : ∀ i ∈ U, 16*(q₀:ℝ)*a i + 16*(q₁:ℝ)*b i ≤ h i) :
    (∏ i ∈ U, ‖mixed (v i) z‖^h i) ≤
      ‖weighted U a v‖^(2*q₀)*‖weighted U b v‖^(2*q₁)+2*Real.exp (-(q₀:ℝ)) := by
  let A := ∏ i ∈ U, ‖mixed (v i) z‖^(16*(q₀:ℝ)*a i)
  let B := ∏ i ∈ U, ‖mixed (v i) z‖^(16*(q₁:ℝ)*b i)
  let X := ‖weighted U a v‖^(2*q₀)
  let Y := ‖weighted U b v‖^(2*q₁)
  let E := Real.exp (-(q₀:ℝ))
  let F := Real.exp (-(q₁:ℝ))
  have hsplit : (∏ i ∈ U, ‖mixed (v i) z‖^h i) ≤ A*B := by
    unfold A B
    rw [← prod_mul_distrib]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro i hi
    have hpa : 0 ≤ 16*(q₀:ℝ)*a i := mul_nonneg (by positivity) (ha i hi)
    have hpb : 0 ≤ 16*(q₁:ℝ)*b i := mul_nonneg (by positivity) (hb i hi)
    exact (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (norm_bound (hv i hi) hz)
      (add_nonneg hpa hpb) (fit i hi)).trans_eq
      (Real.rpow_add_of_nonneg (norm_nonneg _) hpa hpb)
  have hA : A ≤ X+E := shared_exp U a v z q₀ ha ha1 hv hz
  have hB : B ≤ Y+F := shared_exp U b v z q₁ hb hb1 hv hz
  have hB0 : 0 ≤ B := prod_nonneg fun _ _ => by positivity
  have hB1 : B ≤ 1 := prod_le_one₀ (fun _ _ => by positivity)
    (fun i hi => Real.rpow_le_one (norm_nonneg _) (norm_bound (hv i hi) hz) (mul_nonneg (by positivity) (hb i hi)))
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X ≤ 1 := pow_le_one₀ (norm_nonneg _) (disk_sum ha ha1 hv)
  have hEF : F ≤ E := Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hq))
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  have hF0 : 0 ≤ F := Real.exp_nonneg _
  change _ ≤ X*Y+2*E
  calc
    _ ≤ A*B := hsplit
    _ ≤ (X+E)*B := mul_le_mul_of_nonneg_right hA hB0
    _ = X*B+E*B := by ring
    _ ≤ X*(Y+F)+E := add_le_add (mul_le_mul_of_nonneg_left hB hX0)
      (mul_le_of_le_one_right hE0 hB1)
    _ ≤ _ := by
      have hh := mul_le_of_le_one_left hF0 hX1
      linarith

end
end MultiplicationBudget.OriginalOuter
