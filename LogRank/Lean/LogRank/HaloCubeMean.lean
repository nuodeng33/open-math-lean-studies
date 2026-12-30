module

public import LogRank.HaloCubeTrace
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul

/-! A correlation bound for unit vectors depending arbitrarily on the whole sign pattern. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Matrix BinaryGrowth
open scoped Classical

variable {r : ℕ} {I J : Type} [Fintype I] [Fintype J]

private theorem ray_power {T : Matrix I I ℝ} (h : T.PosSemidef) (v : I → ℝ)
    (hv : v ⬝ᵥ v = 1) (d : ℕ) :
    (v ⬝ᵥ T *ᵥ v)^d ≤ (T^d).trace := by
  obtain ⟨O, t, h₁, h₂, ht, he⟩ := Angle.decompose h
  let w := Oᵀ *ᵥ v
  have hs : ∑ i, (w i)^2 = 1 := by
    simp only [sq]
    change (Oᵀ *ᵥ v) ⬝ᵥ (Oᵀ *ᵥ v) = 1
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
      h₁, one_mulVec, hv]
  have hq : v ⬝ᵥ T *ᵥ v = ∑ i, (w i)^2 * t i := by
    rw [he, rebuild, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose]
    change w ⬝ᵥ diagonal t *ᵥ w = _
    rw [dotProduct]
    refine sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]
    ring
  have hp : T^d = rebuild O (fun i => (t i)^d) := by
    induction d with
    | zero => simp only [pow_zero, rebuild, diagonal_one, Matrix.mul_one, h₁]
    | succ d ih =>
      rw [pow_succ, ih, he, Angle.build_prod h₂]
      simp only [pow_succ]
  rw [hq, hp, rebuild, trace_mul_comm, ← Matrix.mul_assoc, h₂, Matrix.one_mul,
    trace_diagonal]
  have hj := (convexOn_pow (𝕜 := ℝ) d).map_sum_le
    (fun i _ => sq_nonneg (w i)) hs (p := t) (fun i _ => ht i)
  simp only [smul_eq_mul] at hj
  apply hj.trans
  apply sum_le_sum
  intro i hi
  exact mul_le_of_le_one_left (pow_nonneg (ht i) _)
    ((single_le_sum (f := fun i => (w i)^2) (fun _ _ => sq_nonneg _) hi).trans_eq hs)

private theorem ray_trace (M : Matrix J I ℝ) (v : I → ℝ) (u : J → ℝ)
    (hv : v ⬝ᵥ v = 1) (hu : u ⬝ᵥ u = 1) (d : ℕ) :
    (u ⬝ᵥ M *ᵥ v)^(2*d) ≤ ((Mᵀ * M)^d).trace := by
  have he : (u ⬝ᵥ M *ᵥ v)^2 ≤ v ⬝ᵥ (Mᵀ * M) *ᵥ v := by
    rw [← mulVec_mulVec, dotProduct_mulVec v, ← mulVec_transpose, transpose_transpose]
    simpa only [hu, one_mul] using Angle.cs u (M *ᵥ v)
  rw [pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) he d).trans (ray_power (Angle.transpose_pos M) v hv d)

private theorem forward_moment (z : (Fin r → Bool) → I → ℝ)
    (u : (Fin r → Bool) → J → ℝ) (L : Fin r → Matrix J I ℝ)
    (c : Fin r → ℝ) (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hc : ∀ j, 0 ≤ c j) (hl : ∀ j, bounded (L j) ((c j)^2)) (d : ℕ) :
    (∑ x, (u x ⬝ᵥ matrixSum L x *ᵥ z x)^(2*d)) ≤
      (Fintype.card I:ℝ) * ∑ x, scalarSum c x ^ (2*d) :=
  (sum_le_sum (s := univ) (fun x _ => ray_trace (matrixSum L x) _ _ (hz x) (hu x) d)).trans
    (trace_compare L c hc hl d)

theorem cube_moment_compare (z : (Fin r → Bool) → I → ℝ)
    (u : (Fin r → Bool) → J → ℝ) (L : Fin r → Matrix J I ℝ)
    (c : Fin r → ℝ) (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hc : ∀ j, 0 ≤ c j) (hl : ∀ j, bounded (L j) ((c j)^2)) (d : ℕ) :
    (∑ x, (u x ⬝ᵥ matrixSum L x *ᵥ z x)^(2*d)) ≤
      (min (Fintype.card I) (Fintype.card J):ℝ) * ∑ x, scalarSum c x ^ (2*d) := by
  rcases le_total (Fintype.card I:ℝ) (Fintype.card J:ℝ) with h | h
  · rw [min_eq_left h]
    exact forward_moment z u L c hz hu hc hl d
  rw [min_eq_right h]
  have he (x : Fin r → Bool) :
      u x ⬝ᵥ matrixSum L x *ᵥ z x =
        z x ⬝ᵥ matrixSum (fun j => (L j)ᵀ) x *ᵥ u x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    simp only [matrixSum, transpose_sum, transpose_smul]
  simp_rw [he]
  exact forward_moment u z (fun j => (L j)ᵀ) c hu hz hc
    (fun j => (hl j).transposed (sq_nonneg _)) d

theorem cube_moment (z : (Fin r → Bool) → I → ℝ)
    (u : (Fin r → Bool) → J → ℝ) (L : Fin r → Matrix J I ℝ)
    (c : Fin r → ℝ) (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hc : ∀ j, 0 ≤ c j) (hl : ∀ j, bounded (L j) ((c j)^2)) (d : ℕ) :
    (∑ x, (u x ⬝ᵥ matrixSum L x *ᵥ z x)^(2*d)) ≤
      (Fintype.card (Fin r → Bool):ℝ) *
        ((min (Fintype.card I) (Fintype.card J):ℝ) * pairCost d * (∑ j, c j ^ 2)^d) := by
  apply (cube_moment_compare z u L c hz hu hc hl d).trans
  exact (mul_le_mul_of_nonneg_left (scalar_moment c d) (by positivity)).trans_eq (by ring)

theorem cube_mean_compare (z : (Fin r → Bool) → I → ℝ)
    (u : (Fin r → Bool) → J → ℝ) (L : Fin r → Matrix J I ℝ)
    (c : Fin r → ℝ) (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hc : ∀ j, 0 ≤ c j) (hl : ∀ j, bounded (L j) ((c j)^2)) (d : ℕ) :
    (Fintype.card (Fin r → Bool):ℝ) *
        ((Fintype.card (Fin r → Bool):ℝ)⁻¹ * ∑ x, u x ⬝ᵥ matrixSum L x *ᵥ z x)^(2*d) ≤
      (min (Fintype.card I) (Fintype.card J):ℝ) * ∑ x, scalarSum c x ^ (2*d) := by
  let n : ℝ := Fintype.card (Fin r → Bool)
  have hn : 0 < n := by unfold n; positivity
  have hw : ∑ _ : Fin r → Bool, n⁻¹ = (1:ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have he : Even (2*d) := ⟨d, two_mul _⟩
  have hh := (he.convexOn_pow (𝕜 := ℝ)).map_sum_le
    (fun _ _ => (inv_pos.mpr hn).le) hw
    (p := fun x => u x ⬝ᵥ matrixSum L x *ᵥ z x) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum] at hh
  apply (mul_le_mul_of_nonneg_left hh hn.le).trans
  rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  exact cube_moment_compare z u L c hz hu hc hl d

theorem cube_mean (z : (Fin r → Bool) → I → ℝ)
    (u : (Fin r → Bool) → J → ℝ) (L : Fin r → Matrix J I ℝ)
    (c : Fin r → ℝ) (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hc : ∀ j, 0 ≤ c j) (hl : ∀ j, bounded (L j) ((c j)^2)) (d : ℕ) :
    ((Fintype.card (Fin r → Bool):ℝ)⁻¹ * ∑ x, u x ⬝ᵥ matrixSum L x *ᵥ z x)^(2*d) ≤
      (min (Fintype.card I) (Fintype.card J):ℝ) * pairCost d * (∑ j, c j ^ 2)^d := by
  have hn : 0 < (Fintype.card (Fin r → Bool):ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hn).mp
  apply (cube_mean_compare z u L c hz hu hc hl d).trans
  exact (mul_le_mul_of_nonneg_left (scalar_moment c d) (by positivity)).trans_eq (by ring)

end LogRank.Halo
