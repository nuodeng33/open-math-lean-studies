module

public import TR03.Comparison
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deleting coordinates of a precision with a positive floor.
Each deleted coordinate costs at most the reciprocal floor in inverse trace. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Sq ι} {a : ℝ}

theorem trace_pos_prod (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ trace (A*B) := by
  obtain ⟨D,hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hD,star_eq_conjTranspose,Matrix.mul_assoc,trace_mul_comm]
  have hx := hB.conjTranspose_mul_mul_same Dᴴ
  rw [conjTranspose_conjTranspose] at hx
  exact hx.trace_nonneg

theorem shifted_inverse (hA : A.PosDef) (ha : (A - a • (1 : Sq ι)).PosSemidef) :
    (A⁻¹ - a • (A⁻¹ * A⁻¹)).PosSemidef := by
  have hh := ha.conjTranspose_mul_mul_same A⁻¹
  rw [hA.inv.isHermitian.eq,Matrix.mul_sub,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
    Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul] at hh
  exact hh

theorem saved_trace (G : Sq ι) (I : Finset ι) :
    G.trace - err G I = trace ((principal G I)⁻¹ * principal (G * G) I) := by
  rw [err,residual_eq,trace_sub,sub_sub_cancel,trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (inc I)ᵀ G,sandwich,trace_mul_comm]

theorem delete_cost (hA : A.PosDef) (ha : (A - a • (1 : Sq ι)).PosSemidef)
    (I : Finset ι) : a * ((A⁻¹).trace - invTrace A Iᶜ) ≤ (I.card : ℝ) := by
  have hU := (pos_principal hA.inv I)
  have he := trace_pos_prod hU.inv.posSemidef (principal_psd (shifted_inverse hA ha) I)
  have hu : principal (A⁻¹ - a • (A⁻¹ * A⁻¹)) I =
      principal A⁻¹ I - a • principal (A⁻¹ * A⁻¹) I := rfl
  rw [hu,Matrix.mul_sub,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hU.det_pos.ne'),
    Matrix.mul_smul,trace_sub,trace_one,Fintype.card_coe,trace_smul,smul_eq_mul,
    ← saved_trace,schur hA.inv,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
    at he
  exact sub_nonneg.mp he

theorem delete_lower (hA : A.PosDef) (ha : (A - a • (1 : Sq ι)).PosSemidef)
    (hp : 0 < a) (S : Finset ι) :
    (A⁻¹).trace ≤ invTrace A S + (Fintype.card ι - (S.card : ℝ)) / a := by
  have he := delete_cost hA ha Sᶜ
  rw [card_compl,compl_compl,Nat.cast_sub (card_le_univ _)] at he
  rw [← sub_le_iff_le_add',le_div_iff₀ hp,mul_comm]
  exact he

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype ι] in
theorem invTrace_image (A : Sq ι) {f : κ → ι} (hf : Function.Injective f) :
    invTrace A (univ.image f) = ((A.submatrix f f)⁻¹).trace := by
  let d (i : κ) : ↥(univ.image f) := ⟨f i,mem_image_of_mem f (mem_univ _)⟩
  have hd : Function.Bijective d := by
    refine ⟨fun i j h => hf (congrArg (fun x : ↥(univ.image f) => x.val) h),fun x => ?_⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp x.property
    exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective d hd
  let B := principal A (univ.image f)
  have he : A.submatrix f f = B.submatrix e e := rfl
  rw [he,inv_submatrix_equiv]
  exact (Fintype.sum_equiv e (fun i => (B⁻¹) (e i) (e i))
    (fun j => (B⁻¹) j j) (fun _ => rfl)).symm

theorem invTrace_le (hA : A.PosDef) (I : Finset ι) : invTrace A I ≤ (A⁻¹).trace := by
  have h₂ : (A⁻¹ * A⁻¹).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self A⁻¹
    rwa [hA.inv.isHermitian.eq] at h
  have hh := trace_pos_prod (pos_principal hA.inv Iᶜ).inv.posSemidef
    (principal_psd h₂ Iᶜ)
  rw [← saved_trace,schur hA.inv,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
    compl_compl,sub_nonneg] at hh
  exact hh

theorem invTrace_sub (hA : A.PosDef) {f : κ → ι} (hf : Function.Injective f) :
    ((A.submatrix f f)⁻¹).trace ≤ (A⁻¹).trace :=
  (invTrace_image A hf).ge.trans (invTrace_le hA _)

theorem delete_sub (hA : A.PosDef) (ha : (A - a • (1 : Sq ι)).PosSemidef)
    (hp : 0 < a) {f : κ → ι} (hf : Function.Injective f) :
    (A⁻¹).trace ≤ ((A.submatrix f f)⁻¹).trace +
      ((Fintype.card ι : ℝ) - Fintype.card κ) / a := by
  have h := delete_lower hA ha hp (univ.image f)
  rwa [invTrace_image A hf,card_image_of_injective _ hf,card_univ] at h

omit [Fintype ι] [Fintype κ] in
theorem floor_sub (ha : (A - a • (1 : Sq ι)).PosSemidef) {f : κ → ι}
    (hf : Function.Injective f) :
    (A.submatrix f f - a • (1 : Sq κ)).PosSemidef := by
  have hx := ha.submatrix f
  change (A.submatrix f f - a • (1 : Sq ι).submatrix f f).PosSemidef at hx
  rwa [Matrix.submatrix_one _ hf] at hx

theorem inverse_scaled (hA : A.PosDef) {t : ℝ} (ht : 0 < t) :
    (t • A)⁻¹ = t⁻¹ • A⁻¹ := by
  apply inv_eq_left_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ ht.ne',one_smul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]

theorem cost_scaled (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : 0 < t)
    (h : (B - t • A).PosSemidef) : t * (B⁻¹).trace ≤ (A⁻¹).trace := by
  have hp : (t • A).PosDef := hA.smul ht
  have hu := (inv_anti hp hB h).trace_nonneg
  rw [trace_sub,sub_nonneg,inverse_scaled hA ht,trace_smul,smul_eq_mul,le_inv_mul_iff₀ ht] at hu
  exact hu

end TR03
