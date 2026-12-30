module

public import LogRank.HaloCubeError

/-! Width and price bounds for exact or approximate extraction of all the
coordinate signs from the full Boolean cube. All logarithms are natural. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Matrix Real

variable {r : ℕ} {I J : Type} [Fintype I] [Fintype J]

theorem cube_rms {a e : ℝ} (ha : 0 < a) (he : 0 ≤ e) (he' : e ≤ 1)
    (z : (Fin r → Bool) → I → ℝ) (u : (Fin r → Bool) → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (herr : ∀ j, (∑ x, readError z u L j x) ≤
      (Fintype.card (Fin r → Bool):ℝ) * e^2) :
    (r:ℝ) * binaryPrice ((1-e) / √a) ≤
      log (2 * (min (Fintype.card I) (Fintype.card J):ℝ)) ∧
    (r:ℝ) * (1-e)^2 ≤
      2 * a * log (2 * (min (Fintype.card I) (Fintype.card J):ℝ)) := by
  have h := cube_noisy z u L (fun _ => a) (fun _ => e) (fun _ => ha)
    hz hu hl (fun _ => ⟨he, he'⟩) herr
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  refine ⟨h.1, ?_⟩
  have ht := h.2
  rw [← mul_div_assoc, div_le_iff₀ ha] at ht
  exact ht.trans_eq (by ring)

theorem cube_harmonic (z : (Fin r → Bool) → I → ℝ) (u : (Fin r → Bool) → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (a : Fin r → ℝ) (ha : ∀ j, 0 < a j)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a j * (v ⬝ᵥ v))
    (he : ∀ x j, L j *ᵥ z x = (if x j then (-1:ℝ) else 1) • u x) :
    (∑ j, binaryPrice ((√(a j))⁻¹)) ≤
      log (2 * (min (Fintype.card I) (Fintype.card J):ℝ)) ∧
    (∑ j, (a j)⁻¹) ≤ 2 * log (2 * (min (Fintype.card I) (Fintype.card J):ℝ)) := by
  have herr (j : Fin r) : (∑ x, readError z u L j x) ≤
      (Fintype.card (Fin r → Bool):ℝ) * (0:ℝ)^2 := by
    simp [readError, he, bitSign]
  simpa only [sub_zero, one_pow, one_div] using
    cube_noisy z u L a (fun _ => 0) ha hz hu hl (fun _ => ⟨le_rfl, zero_le_one⟩) herr

theorem cube_log {a : ℝ} (ha : 0 < a)
    (z : (Fin r → Bool) → I → ℝ) (u : (Fin r → Bool) → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (he : ∀ x j, L j *ᵥ z x = (if x j then (-1:ℝ) else 1) • u x) :
    (r:ℝ) ≤ 2 * a * log (2 * (min (Fintype.card I) (Fintype.card J):ℝ)) := by
  have herr (j : Fin r) : (∑ x, readError z u L j x) ≤
      (Fintype.card (Fin r → Bool):ℝ) * (0:ℝ)^2 := by
    simp [readError, he, bitSign]
  simpa only [sub_zero, one_pow, mul_one] using
    (cube_rms ha (le_refl 0) zero_le_one z u L hz hu hl herr).2

theorem cube_unit (z : (Fin r → Bool) → I → ℝ) (u : (Fin r → Bool) → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ v ⬝ᵥ v)
    (he : ∀ x j, L j *ᵥ z x = (if x j then (-1:ℝ) else 1) • u x) :
    2^r ≤ 2 * min (Fintype.card I) (Fintype.card J) := by
  have hh (j) (v : I → ℝ) : (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ (1:ℝ) * (v ⬝ᵥ v) := by
    rw [one_mul]
    exact hl j v
  have hm : (1:ℝ) ≤ min (Fintype.card I:ℝ) (Fintype.card J:ℝ) := by
    simpa only [pow_zero, mul_one, mul_zero] using
      cube_strong zero_le_one z u L hz hu hh he 0
  have hp : binaryPrice 1 = log 2 := by
    unfold binaryPrice
    rw [one_add_one_eq_two, sub_self, zero_mul]
    ring
  have hx := (cube_harmonic z u L (fun _ => 1) (fun _ => zero_lt_one) hz hu hh he).1
  simp only [Real.sqrt_one, inv_one, hp, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hx
  have he' := Real.exp_le_exp.mpr hx
  rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ) < 2),
    Real.exp_log (mul_pos (by norm_num) (zero_lt_one.trans_le hm))] at he'
  exact_mod_cast he'

end LogRank.Halo
