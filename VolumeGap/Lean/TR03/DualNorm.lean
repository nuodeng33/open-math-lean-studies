module

public import TR03.DualSelect
public import TR03.ReverseGram
public import TR03.Predict
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Selection of a common weighted set for two real decompositions of the
identity. We use a double barrier as in the deterministic sparsification
argument of Boutsidis, Drineas and Magdon-Ismail (2011). -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Dual
open Matrix Finset
variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {A : Sq ι} {B : Sq κ}

def en (Z : Matrix ν κ ℝ) := (Zᵀ * Z).trace

omit [DecidableEq ν] [DecidableEq κ] in
theorem en_rows (Z : Matrix ν κ ℝ) : en Z = (Z*Zᵀ).trace :=
  Matrix.trace_mul_comm _ _

omit [DecidableEq ν] [DecidableEq κ] in
theorem en_nonneg (Z : Matrix ν κ ℝ) : 0 ≤ en Z := by
  simpa only [en,conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_conjTranspose_mul_self Z).trace_nonneg

omit [DecidableEq ν] [DecidableEq κ] in
theorem en_sub (Z H : Matrix ν κ ℝ) : en (Z-H) ≤ 2*(en Z + en H) := by
  have hp := en_nonneg (Z+H)
  simp only [en,transpose_sub,transpose_add,Matrix.sub_mul,Matrix.add_mul,
    Matrix.mul_add,Matrix.mul_sub,trace_add,trace_sub] at hp ⊢
  linarith

omit [DecidableEq ν] [DecidableEq κ] in
theorem en_add (Z H : Matrix ν κ ℝ) (hh : Zᵀ*H=0) : en (Z+H) = en Z + en H := by
  have hu := congrArg Matrix.transpose hh
  rw [transpose_mul,transpose_transpose,transpose_zero] at hu
  rw [en,transpose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hh,hu,
    add_zero,zero_add,trace_add]
  rfl

omit [DecidableEq ν] [DecidableEq κ] in
theorem en_iso {X : Matrix ν ι ℝ} (hx : Xᵀ*X=1) (Z : Matrix ι κ ℝ) :
    en (X*Z) = en Z := by
  rw [en,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᵀ,hx,Matrix.one_mul]
  rfl

omit [DecidableEq κ] [DecidableEq ν] in
theorem en_bound {c : ℝ} {D : Matrix ν ι ℝ} (hd : (c • (1:Sq ι)-Dᵀ*D).PosSemidef)
    (Z : Matrix ι κ ℝ) : en (D*Z) ≤ c * en Z := by
  have hh := (psd_pull hd Z).trace_nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,trace_sub,
    trace_smul,smul_eq_mul,sub_nonneg] at hh
  simp only [en,transpose_mul,Matrix.mul_assoc] at hh ⊢
  exact hh

theorem left (D : Matrix κ ι ℝ) (h : ((12:ℝ) • (Dᵀ*D) - 1).PosDef) :
    ∃ L : Matrix ι κ ℝ, L*D=1 ∧ ((12:ℝ) • (1:Sq κ) - Lᵀ*L).PosSemidef := by
  have hd : (Dᵀ*D).PosDef := by
    have hh := h.add (PosDef.one (n := ι) (R := ℝ))
    rw [sub_add_cancel] at hh
    have hp := hh.smul (show (0:ℝ) < 12⁻¹ by norm_num)
    rwa [smul_smul,inv_mul_cancel₀ (by norm_num : (12:ℝ) ≠ 0),one_smul] at hp
  let L := (Dᵀ*D)⁻¹*Dᵀ
  have hl : L*D=1 := by
    unfold L
    rw [Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.det_pos.ne')]
  have hp : Projection (D*L) := by
    refine ⟨?_,?_⟩
    · unfold L
      rw [transpose_mul,transpose_mul,transpose_transpose,transpose_pd hd.inv,Matrix.mul_assoc]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc L,hl,Matrix.one_mul]
  refine ⟨L,hl,?_⟩
  have hu := psd_pull h.posSemidef L
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.mul_assoc Lᵀ,Matrix.mul_assoc Dᵀ,← Matrix.mul_assoc,← transpose_mul,hp.symm,hp.idem] at hu
  have hs := (hp.compl.psd.smul (show (0:ℝ) ≤ 12 by norm_num)).add hu
  rw [smul_sub,sub_add_sub_cancel] at hs
  exact hs

end TR03.Dual
