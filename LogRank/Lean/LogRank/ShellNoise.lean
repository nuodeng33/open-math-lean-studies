module

public import LogRank.ShellNoiseBound
public import LogRank.ShellWeight

/-! Approximate coordinate access on the full cube still gives a common
affinity certificate. The errors may be measured in mean square. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Finset Matrix Angle Real Fork
open scoped Classical
variable {r : ℕ} {I J : Type} [Fintype I] [Fintype J] {a ε : ℝ}
variable {B C : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ}

private theorem gram_under {X : Type} [Fintype X] (Z : Matrix X I ℝ)
    (L : Matrix J I ℝ) (hl : ∀ v, (L *ᵥ v) ⬝ᵥ (L *ᵥ v) ≤ a * (v ⬝ᵥ v)) :
    (a • (Z * Zᵀ) - Z * Lᵀ * (Z * Lᵀ)ᵀ).PosSemidef := by
  have hp : (a • (1 : Matrix I I ℝ) - Lᵀ * L).PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
        transpose_sub, transpose_mul, transpose_transpose, transpose_smul, transpose_one]
    intro v
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      smul_eq_mul, one_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      transpose_transpose]
    exact sub_nonneg.mpr (hl v)
  have hh := sandwich hp Z
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at hh
  simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using hh

private def target (u : (Fin r → ZMod 2) → J → ℝ) (j : Fin r) : Matrix (Fin r → ZMod 2) J ℝ :=
  Matrix.of fun i => (if i j = 0 then (1:ℝ) else -1) • u i

private theorem target_gram (u : (Fin r → ZMod 2) → J → ℝ) (j : Fin r) :
    target u j * (target u j)ᵀ =
      twist (Pi.single j 1) (Matrix.of u * (Matrix.of u)ᵀ) := by
  have hw (x : (Fin r → ZMod 2)) : walshChar (Pi.single j 1) x =
      (if x j = 0 then (1:ℝ) else -1) := by
    rw [walshChar_symm, walshChar, dotProduct_single_one]
  ext x y
  simp only [target, twist, of_apply, character_add]
  simp only [hw, Matrix.mul_apply, transpose_apply, of_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem target_error (z : (Fin r → ZMod 2) → I → ℝ) (u : (Fin r → ZMod 2) → J → ℝ)
    (L : Matrix J I ℝ) (j : Fin r) :
    mass (Matrix.of z * Lᵀ - target u j) =
    ∑ i, (let v := L *ᵥ z i - (if i j = 0 then (1:ℝ) else -1) • u i; v ⬝ᵥ v) := by
  rw [mass_sum]
  apply sum_congr rfl
  intro i _
  have he (k : J) : (Matrix.of z * Lᵀ) i k = (L *ᵥ z i) k := by
    change z i ⬝ᵥ L k = L k ⬝ᵥ z i
    rw [dotProduct_comm]
  simp only [Matrix.sub_apply, he, target, of_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct, Pi.sub_apply, sq]

private theorem noise_core (z : (Fin r → ZMod 2) → I → ℝ) (u : (Fin r → ZMod 2) → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (hb : B.PosSemidef) (hs : B * B = Matrix.of u * (Matrix.of u)ᵀ)
    (hc : C.PosSemidef) (hcE : C * C = a • (Matrix.of z * (Matrix.of z)ᵀ))
    (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (hε : 0 ≤ ε) (hε' : ε < 1)
    (herr : ∀ j, (∑ i, (let v := L j *ᵥ z i - (if i j = 0 then (1:ℝ) else -1) • u i; v ⬝ᵥ v)) ≤ ε^2 * Fintype.card (Fin r → ZMod 2)) (j : Fin r) :
    (1-ε) * √(1-ε) * Fintype.card (Fin r → ZMod 2) ≤ (C * twist (Pi.single j 1) B).trace ∧
      (ε ≤ 1/2 → (1-ε) * Fintype.card (Fin r → ZMod 2) ≤ (C * twist (Pi.single j 1) B).trace) := by
  have hm : mass (target u j) = (Fintype.card (Fin r → ZMod 2):ℝ) := by
    rw [mass, target_gram, twist_trace]
    exact trace_one_diag (O := Matrix.of u * (Matrix.of u)ᵀ) (fun i => hu i)
  have hx := affinity_noise (target u j) (Matrix.of z * (L j)ᵀ)
    (twist_psd hb (Pi.single j 1)) (by rw [twist_square, hs, target_gram])
    hc (by rw [hcE]; exact gram_under _ _ (hl j)) hε hε'
    (by rw [hm, target_error]; exact herr j)
  rwa [hm] at hx

private theorem sum_affinity {d : ℝ}
    (h : ∀ j : Fin r, d * Fintype.card (Fin r → ZMod 2) ≤ (C * twist (Pi.single j 1) B).trace) :
    d * (r:ℝ) * Fintype.card (Fin r → ZMod 2) ≤ (C * totalTwist B).trace := by
  rw [totalTwist, Matrix.mul_sum, trace_sum]
  have hs := sum_le_sum (s := univ) fun j _ => h j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact le_trans (le_of_eq (by ring)) hs

theorem noise_trace_full (z : (Fin r → ZMod 2) → I → ℝ) (u : (Fin r → ZMod 2) → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (hb : B.PosSemidef) (hs : B * B = Matrix.of u * (Matrix.of u)ᵀ)
    (hc : C.PosSemidef) (hcE : C * C = a • (Matrix.of z * (Matrix.of z)ᵀ))
    (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (hε : 0 ≤ ε) (hε' : ε < 1)
    (herr : ∀ j, (∑ i, (let v := L j *ᵥ z i - (if i j = 0 then (1:ℝ) else -1) • u i; v ⬝ᵥ v)) ≤ ε^2 * Fintype.card (Fin r → ZMod 2)) :
    (1-ε) * √(1-ε) * (r:ℝ) * Fintype.card (Fin r → ZMod 2) ≤ (C * totalTwist B).trace :=
  sum_affinity fun j => (noise_core z u L hb hs hc hcE hu hl hε hε' herr j).1

theorem noise_trace (z : (Fin r → ZMod 2) → I → ℝ) (u : (Fin r → ZMod 2) → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (hb : B.PosSemidef) (hs : B * B = Matrix.of u * (Matrix.of u)ᵀ)
    (hc : C.PosSemidef) (hcE : C * C = a • (Matrix.of z * (Matrix.of z)ᵀ))
    (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/2)
    (herr : ∀ j, (∑ i, (let v := L j *ᵥ z i - (if i j = 0 then (1:ℝ) else -1) • u i; v ⬝ᵥ v)) ≤ ε^2 * Fintype.card (Fin r → ZMod 2)) :
    (1-ε) * (r:ℝ) * Fintype.card (Fin r → ZMod 2) ≤ (C * totalTwist B).trace :=
  sum_affinity fun j =>
    (noise_core z u L hb hs hc hcE hu hl hε (by linarith) herr j).2 hε'

end LogRank.Shell
