module

public import TensorFrontiers.TR19.Reduction.Saturate
public import TensorFrontiers.TR19.Reduction.Append

/-! Equality in the slicing bound is equivalent to equality on every unit prefix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q d : ℕ}

namespace Reduction


variable {n : Fin d → ℕ} {C : ℝ}

/-- The tensor ratio is also the reciprocal square root of the maximal
squared Frobenius norm in the spectral unit ball. -/
theorem normalize_bound (hn : ∀ i, 0 < n i) (hc : 0 < C)
    (hb : ∀ T, spectral n T ≤ 1 → frobSq n T ≤ C) :
    1 / Real.sqrt C ≤ tau n ∧
    (tau n = 1 / Real.sqrt C ↔ ∃ T, spectral n T ≤ 1 ∧ frobSq n T = C) := by
  obtain ⟨T,hT,he⟩ := tau_attained n hn
  have ht := tau_pos n hn
  have hs := Real.sqrt_pos.mpr hc
  let U : Tensor n := fun i => T i / tau n
  have hu : spectral n U = 1 := by
    rw [show U = fun i => T i / tau n from rfl, spectral_div n hn,
      he, abs_of_pos ht, div_self ht.ne']
  have hv : frobSq n U = 1 / tau n ^ 2 := by
    unfold frobSq U
    simp_rw [div_pow, ← Finset.sum_div]
    rw [show ∑ i, T i ^ 2 = 1 from hT]
  have hlow : 1 / Real.sqrt C ≤ tau n := by
    have h := hb U hu.le
    rw [hv, div_le_iff₀ (sq_pos_of_pos ht)] at h
    apply (div_le_iff₀ hs).mpr
    apply (sq_le_sq₀ zero_le_one (mul_nonneg ht.le hs.le)).mp
    rwa [one_pow,mul_pow,Real.sq_sqrt hc.le,mul_comm]
  refine ⟨hlow,fun h => ⟨U,hu.le,?_⟩,?_⟩
  · rw [hv,h,div_pow,one_pow,Real.sq_sqrt hc.le,one_div,one_div,inv_inv]
  rintro ⟨X,hX,hx⟩
  apply le_antisymm _ hlow
  apply (le_div_iff₀ hs).mpr
  have hx' := (tau_isGreatest n hn).1 X
  rw [hx] at hx'
  exact hx'.trans hX

theorem sharp (L : List ℕ) (hL : ∀ i ∈ L, 0 < i) (hn : ∀ i, 0 < n i)
    (hc : 0 < C) (hb : ∀ T, spectral n T ≤ 1 → frobSq n T ≤ C) :
    1 / Real.sqrt (L.prod * C) ≤ tau (prependMany L n) ∧
    (tau (prependMany L n) = 1 / Real.sqrt (L.prod * C) ↔
      ∃ A : Index (shape L) → Tensor n, ∀ x, unitInputs (shape L) x →
        spectral n (value (shape L) A x) ≤ 1 ∧ frobSq n (value (shape L) A x) = C) := by
  have hp : 0 < (L.prod : ℝ) * C := mul_pos (Nat.cast_pos.mpr (List.prod_pos hL)) hc
  have hwhole (T : Tensor (prependMany L n)) (ht : spectral (prependMany L n) T ≤ 1) :
      frobSq (prependMany L n) T ≤ (L.prod : ℝ) * C := by
    obtain ⟨A,rfl⟩ := exists_flat n L T
    have hv := (spectral_flat n hn L hL A).mp ht
    rw [frobSq_flat]
    exact sum_cap (L := L) A (fun x hx => hb _ (hv x hx))
  obtain ⟨hlow,hi⟩ := normalize_bound (prependMany_pos n hn L hL) hp hwhole
  refine ⟨hlow,hi.trans ?_⟩
  constructor
  · rintro ⟨T,ht,hw⟩
    obtain ⟨A,rfl⟩ := exists_flat n L T
    have hv := (spectral_flat n hn L hL A).mp ht
    rw [frobSq_flat] at hw
    refine ⟨A, fun x hx => ⟨hv x hx, ?_⟩⟩
    exact saturate L A (fun y hy => hb _ (hv y hy)) hw x hx
  · rintro ⟨A,hA⟩
    refine ⟨flat n L A,(spectral_flat n hn L hL A).mpr (fun x hx => (hA x hx).1),?_⟩
    have he (i : Index (shape L)) : frobSq n (A i) = C := by
      simpa only [value_dir] using (hA _ (unit_dir i)).2
    rw [frobSq_flat]
    simp only [he, Finset.sum_const, Finset.card_univ, shape_card, nsmul_eq_mul]

end Reduction

end TensorFrontiers.TR19
