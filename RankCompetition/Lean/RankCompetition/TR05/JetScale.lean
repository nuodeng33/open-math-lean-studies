module

public import RankCompetition.TR05.JetSeparate

/-!
Resolve a moving functional into two fixed linear combinations of shifted coefficients.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial

theorem moment_weight (q n : ℕ) (z s t : ℝ) :
    t^q * moment (q+1) (t*z) (t*s) n = t^n * moment (q+1) z s n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      by_cases h : q = 0 <;> simp [moment,h]
    | 1 =>
      by_cases h : q = 1 <;> simp [moment,h]
    | k+2 =>
      by_cases h : q+1 = k+3
      · have hq : q = k+2 := by omega
        rw [moment,moment,ite_eq_left h,ite_eq_left h,hq]
      rw [moment,moment,ite_eq_right h,ite_eq_right h,
        ← mul_div_assoc,← mul_div_assoc]
      congr 1
      rw [mul_add,mul_add,mul_left_comm (t^q) _ (moment _ _ _ (k+1)),
        mul_left_comm (t^q) _ (moment _ _ _ k),ih _ (by omega),ih _ (by omega)]
      ring

theorem scale_extract (q : ℕ) (a s : ℝ) (p : ℝ[X]) :
    s^q * extractAt (q+1) (s*a) s p = extractAt (q+1) a 1 (p.comp (C s * X)) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,mul_add,hf,hg,add_comp,map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,X_pow_comp,mul_pow,
      ← map_pow,extract_C,extract_C,extract_C,extract_pow,extract_pow]
    have h := moment_weight q n a 1 s
    rw [mul_one] at h
    rw [mul_left_comm,h]

/-- The zero node represents a single cluster even when s is nonzero. -/
theorem extract_zero (q : ℕ) (s : ℝ) (p : ℝ[X]) :
    extractAt (q+1) 0 s p = p.coeff q := by
  suffices h : extractAt (q+1) 0 s = lcoeff ℝ q by rw [h,lcoeff_apply]
  refine through_powers fun n => ?_
  by_cases hn : n ≤ q
  · rw [extract_pow,moment_low _ _ (by omega),lcoeff_apply,coeff_X_pow]
    simp
  rw [lcoeff_apply,coeff_X_pow,ite_eq_right (by omega)]
  apply killed q 0 0 s (by simp)
  simpa using (pow_dvd_pow (X : ℝ[X]) (show q+1 ≤ n by omega))

theorem two_coefficients (a b : ℕ) (v : ℝ)
    (hc : (a+1:ℝ)*v = b+1) (hv : v ≠ -1) :
    ∃ U W : ℝ[X], ∀ (s : ℝ), s ≠ 0 → ∀ p : ℝ[X],
      extractAt (a+1+(b+1)) (s*v) s p =
        (s^(a+1+b))⁻¹ * ((U * taylor v (p.comp (C s * X))).coeff a +
          (W * taylor (-1) (p.comp (C s * X))).coeff b) := by
  obtain ⟨U,W,h⟩ := separate (a := a) (b := b) (z := v) (s := 1)
    (by simpa using hc) hv
  refine ⟨U,W,fun s hs p => ?_⟩
  rw [← h,← Nat.add_assoc (a+1) b 1,← scale_extract (a+1+b) v s p]
  exact (inv_mul_cancel_left₀ (pow_ne_zero _ hs) _).symm

end RankCompetition.TR05.Jet
