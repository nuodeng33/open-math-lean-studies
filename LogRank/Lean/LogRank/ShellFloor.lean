module

public import LogRank.ShellMoment

/-! A price versus dimension lower bound without any restriction on Walsh degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Finset Real
open scoped Classical
open Matrix Fork Halo Layers LogRankConjecture
variable {X Y I J : Type} {n d r k m : ℕ} {f : X → Y → Bool}
variable {a b s t : ℝ}

theorem polynomial_mass (_hk : 0 < k) :
    (4:ℝ)^k * ((2*k).factorial:ℝ) ≤ (16 * (k:ℝ)^2)^k := by
  have h : ((2*k).factorial:ℝ) ≤ (2*(k:ℝ))^(2*k) := by
    exact_mod_cast Nat.factorial_le_pow (2*k)
  apply (mul_le_mul_of_nonneg_left h (show 0 ≤ (4:ℝ)^k by positivity)).trans_eq
  rw [pow_mul, ← mul_pow]
  ring_nf

theorem sharpen {q : ℝ} (hk : 0 < k) (hc : 0 ≤ b)
    (h : (80 * (k:ℝ) * r) ≤ q)
    (hu : q^k ≤ (4:ℝ)^k * ((2*k).factorial : ℝ) * b + (40 * (k:ℝ) * r)^k) :
    ((5:ℝ) * r / (2*k))^k ≤ b := by
  have hm := mul_le_mul_of_nonneg_right (polynomial_mass hk) hc
  have hl : (40 * (k:ℝ) * r)^k + (40 * (k:ℝ) * r)^k ≤ q^k := by
    apply (pow_add_pow_le (by positivity) (by positivity) hk.ne').trans
    exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) k
  have ht : (40 * (k:ℝ) * r)^k ≤ (16 * (k:ℝ)^2)^k * b := by
    linarith only [hl,hu,hm]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (16 * (k:ℝ)^2)^k)
  rw [← mul_pow,show 16 * (k:ℝ)^2 * (5 * r / (2*k)) = 40 * k * r by
    have hkn : (k:ℝ) ≠ 0 := by positivity
    field_simp
    ring]
  exact ht

theorem mass_floor {w : Points r → Points r → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hs : (∑ i, ∑ j, w i j) = 1)
    (hf : ∀ x, 0 ≤ coeff w x) (hm : (∑ x, coeff w x) ≤ b)
    (hk : 0 < k) (hr : 2*k ≤ r)
    (h : 80 * (k:ℝ) * r ≤ avg w (fun z => R z ^ 2)) :
    ((5:ℝ) * r / (2*k))^k ≤ b :=
  sharpen hk ((sum_nonneg fun i _ => hf i).trans hm) h (moment hw hs hf hm hk hr)

theorem floor_of_grams (E O : Matrix (Points r) (Points r) ℝ)
    (ha : 1 ≤ a) (he : E.PosSemidef) (ho : O.PosSemidef)
    (hE : ∀ i, E i i = 1) (hO : ∀ i, O i i = 1)
    (h : ∀ j : Fin r, (a • E - signChange (cubeTable r) (some j) O).PosSemidef)
    (hk : 0 < k) (hr : 80 * (k:ℝ) * a ≤ r) :
    ((5:ℝ) * r / (2*k))^k ≤ O.rank := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨w,hw,hs,hf,hm,hc⟩ := weight_bounds E O ha' he ho hE hO h
  have hr' : 2 * k ≤ r := by
    have step := mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ 80*k)
    exact_mod_cast (show 2 * (k:ℝ) ≤ r by linarith)
  apply mass_floor hw hs hf hm hk hr'
  apply le_of_mul_le_mul_left _ ha'
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right hr
    (Nat.cast_nonneg (α := ℝ) r)).trans (by rw [← sq];exact hc))

end LogRank.Shell
