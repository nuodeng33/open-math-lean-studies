module

public import LogRank.HaloCubeCosh
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The optimal scalar tilt gives the binary relative entropy at each normalized
mean correlation, including its two endpoints. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Matrix Real

variable {r : ℕ} {I J : Type} [Fintype I] [Fintype J]

def binaryPrice (x : ℝ) : ℝ :=
  ((1+x)*log (1+x) + (1-x)*log (1-x)) / 2

private theorem price_eq {x : ℝ} (hx : |x| < 1) :
    let t := (log (1+x) - log (1-x)) / 2
    binaryPrice x = t*x - log (cosh t) := by
  let t := (log (1+x) - log (1-x)) / 2
  have h₁ : 0 < 1+x := by linarith [(abs_lt.mp hx).1]
  have h₂ : 0 < 1-x := by linarith [(abs_lt.mp hx).2]
  have he : exp t = exp (-t) * ((1+x)/(1-x)) := by
    conv => lhs; rw [show t = -t + (log (1+x) - log (1-x)) by unfold t; ring]
    rw [exp_add, exp_sub, exp_log h₁, exp_log h₂]
  have hc : cosh t = exp (-t) / (1-x) := by
    rw [cosh_eq, he]
    field_simp
    ring
  change binaryPrice x = t*x - log (cosh t)
  rw [hc, log_div (exp_pos _).ne' h₂.ne', log_exp]
  unfold t binaryPrice
  ring

private theorem price_total (s : Fin r → ℝ) (m : ℝ) (hs : ∀ j, |s j| ≤ 1)
    (h : ∀ t : Fin r → ℝ, (∑ j, (t j * s j - log (cosh (t j)))) ≤ m) :
    (∑ j, binaryPrice (s j)) ≤ m := by
  let F (b : ℝ) := ∑ j, binaryPrice (b * s j)
  have ht (b : ℝ) (hb : b ∈ Set.Ico (0:ℝ) 1) : F b ≤ m := by
    let t (j : Fin r) := (log (1+b*s j) - log (1-b*s j)) / 2
    have hp (j : Fin r) : |b*s j| < 1 := by
      rw [abs_mul, abs_of_nonneg hb.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hb.1 (hs j)) hb.2
    have he : F b = ∑ j, (t j * (b*s j) - log (cosh (t j))) :=
      sum_congr rfl fun j _ => price_eq (hp j)
    have h₁ : F b = b * (∑ j, (t j * s j - log (cosh (t j)))) +
        (1-b) * (∑ j, (0 * s j - log (cosh (0:ℝ)))) +
        (1-b) * (∑ j, (-log (cosh (t j)))) := by
      rw [he, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [cosh_zero, log_one]
      ring
    have h₂ : (∑ j, (-log (cosh (t j)))) ≤ 0 := by
      apply sum_nonpos
      intro j _
      apply neg_nonpos.mpr
      apply Real.log_nonneg
      nlinarith only [cosh_sq (t j), cosh_pos (t j), sq_nonneg (sinh (t j))]
    rw [h₁]
    have hb' : 0 ≤ 1-b := sub_nonneg.mpr hb.2.le
    have hh := add_le_add (mul_le_mul_of_nonneg_left (h t) hb.1)
      (mul_le_mul_of_nonneg_left (h (fun _ => 0)) hb')
    exact le_trans (add_le_add hh (mul_le_mul_of_nonneg_left h₂ hb')) (by ring_nf; exact le_rfl)
  have hc : Continuous F := by
    apply continuous_finsetSum
    intro j _
    have hv : Continuous (fun b : ℝ => b * s j) := continuous_id.mul continuous_const
    exact ((Real.continuous_mul_log.comp (continuous_const.add hv)).add
      (Real.continuous_mul_log.comp (continuous_const.sub hv))).div_const _
  have hh : (1:ℝ) ∈ closure (Set.Ico (0:ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  simpa only [F, one_mul] using
    (le_on_closure (g := fun _ => m) ht hc.continuousOn continuousOn_const hh)

theorem gain_abs_le (z : (Fin r → Bool) → I → ℝ)
    (u : (Fin r → Bool) → J → ℝ) (L : Fin r → Matrix J I ℝ)
    (a : Fin r → ℝ) (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a j * (v ⬝ᵥ v)) (j : Fin r) :
    |gain z u L j| ≤ √(a j) := by
  have hb (x : Fin r → Bool) : |bitSign x j * (u x ⬝ᵥ L j *ᵥ z x)| ≤ √(a j) := by
    apply le_sqrt_of_sq_le
    rw [sq_abs, mul_pow, bitSign_sq, one_mul]
    have ht := Angle.cs (u x) (L j *ᵥ z x)
    rw [hu, one_mul] at ht
    simpa only [hz, mul_one] using ht.trans (hl j (z x))
  have hn : 0 < (Fintype.card (Fin r → Bool):ℝ) := by positivity
  rw [gain, abs_mul, abs_of_pos (inv_pos.mpr hn), inv_mul_le_iff₀ hn]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := univ) fun x _ => hb x).trans_eq
    (by rw [sum_const, card_univ, nsmul_eq_mul]))

theorem cube_dual (z : (Fin r → Bool) → I → ℝ)
    (u : (Fin r → Bool) → J → ℝ) (L : Fin r → Matrix J I ℝ)
    (a : Fin r → ℝ) (ha : ∀ j, 0 < a j)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a j * (v ⬝ᵥ v))
    (t : Fin r → ℝ) :
    (∑ j, (t j * (gain z u L j / √(a j)) - log (cosh (t j)))) ≤
      log (2 * (min (Fintype.card I) (Fintype.card J):ℝ)) := by
  have hh := cube_variational z u L a (fun j => t j / √(a j))
    (fun j => (ha j).le) hz hu hl
  apply le_trans _ hh
  apply sum_le_sum
  intro j _
  rw [div_mul_cancel₀ (t j) (sqrt_pos.mpr (ha j)).ne', div_mul_eq_mul_div, mul_div_assoc]

theorem cube_entropy (z : (Fin r → Bool) → I → ℝ)
    (u : (Fin r → Bool) → J → ℝ) (L : Fin r → Matrix J I ℝ)
    (a : Fin r → ℝ) (ha : ∀ j, 0 < a j)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a j * (v ⬝ᵥ v)) :
    (∑ j, binaryPrice (gain z u L j / √(a j))) ≤
      log (2 * (min (Fintype.card I) (Fintype.card J):ℝ)) := by
  refine price_total _ _ (fun j => ?_) (cube_dual z u L a ha hz hu hl)
  rw [abs_div, abs_of_pos (sqrt_pos.mpr (ha j)), div_le_one (sqrt_pos.mpr (ha j))]
  exact gain_abs_le z u L a hz hu hl j

theorem cube_energy (z : (Fin r → Bool) → I → ℝ)
    (u : (Fin r → Bool) → J → ℝ) (L : Fin r → Matrix J I ℝ)
    (a : Fin r → ℝ) (ha : ∀ j, 0 < a j)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a j * (v ⬝ᵥ v)) :
    (∑ j, gain z u L j ^ 2 / a j) ≤
      2 * log (2 * (min (Fintype.card I) (Fintype.card J):ℝ)) := by
  let s (j : Fin r) := gain z u L j / √(a j)
  apply le_trans _ (mul_le_mul_of_nonneg_left (cube_dual z u L a ha hz hu hl s)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have he : log (cosh (s j)) ≤ s j ^ 2 / 2 := by
    simpa only [log_exp] using log_le_log (cosh_pos _) (cosh_le_exp_half_sq (s j))
  have hh : gain z u L j ^ 2 / a j = s j ^ 2 := by
    dsimp only [s]
    rw [div_pow, Real.sq_sqrt (ha j).le]
  rw [hh]
  change s j ^ 2 ≤ 2 * (s j * s j - log (cosh (s j)))
  linarith only [he]

end LogRank.Halo
