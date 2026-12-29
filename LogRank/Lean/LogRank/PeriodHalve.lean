module

public import LogRank.PeriodCube
public import LogRank.JetProjection
public import LogRank.Splice
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Volume and squared-length cost of halving one subspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

open Module
variable {U : Angle.Functions J} {h m c : ℕ}

theorem orthonormal (F : Angle.Frame U) : F.Bᵀ * F.B = 1 := by
  let D := F.Bᵀ * F.B
  have hd : D.trace = (finrank ℝ U : ℝ) := by
    unfold D
    rw [Matrix.trace_mul_comm]
    exact F.sum
  have h₂ : (D * D).trace = (finrank ℝ U : ℝ) := by
    unfold D
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm _ F.B,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_assoc (F.B * F.Bᵀ),F.idem]
    exact F.sum
  have hs : squareSize (1-D) = 0 := by
    have ht : ((1-D)*(1-D)).trace = squareSize (1-D) := by
      simpa only [sq] using size_trace (M := 1-D) (by simp [D])
    rw [← ht,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_one,trace_sub,trace_sub,trace_sub,trace_one,Fintype.card_fin,hd,h₂]
    ring
  have hh (i j) : (1-D) i j = 0 := by
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    rw [← hs]
    exact (single_le_sum (f := fun j => ((1-D) i j)^2) (fun _ _ => sq_nonneg _)
      (mem_univ j)).trans (single_le_sum (fun i _ => sum_nonneg fun _ _ => sq_nonneg _)
      (mem_univ i))
  exact (sub_eq_zero.mp (Matrix.ext fun i j => hh i j)).symm

def halve (F : Angle.Frame U) : Matrix J J ℝ := 1 - (1/2 : ℝ) • F.op

theorem halve_det (F : Angle.Frame U) : (halve F).det = (1/2 : ℝ)^finrank ℝ U := by
  rw [halve,Angle.Frame.op,← Matrix.smul_mul,det_one_sub_mul_comm,Matrix.mul_smul,
    orthonormal]
  rw [show (1 : Matrix (Fin (finrank ℝ U)) _ ℝ) - (1/2 : ℝ) • 1 =
    (1/2:ℝ) • 1 by
      rw [sub_eq_iff_eq_add,← add_smul]
      norm_num,det_smul,det_one,mul_one,Fintype.card_fin]

theorem scaled (a : ℝ) (v : J → ℝ) : en (a • v) = a^2 * en v := by
  simp only [en,smul_dotProduct,dotProduct_smul,smul_eq_mul,sq,mul_assoc]

theorem halve_en (F : Angle.Frame U) (v : J → ℝ) :
    en (halve F *ᵥ v) = en v - 3/4 * en (F.op *ᵥ v) := by
  have he := square_response F.trans v
  rw [sq,show F.op * F.op = F.op from F.idem,response] at he
  rw [halve,sub_mulVec,one_mulVec,smul_mulVec,en_sub,scaled,dotProduct_smul,
    smul_eq_mul,he]
  ring

theorem halve_contractive (F : Angle.Frame U) : Contractive (halve F) := by
  intro v
  change en (halve F *ᵥ v) ≤ en v
  rw [halve_en]
  exact sub_le_self _ (mul_nonneg (by norm_num) (en_nn _))

end LogRank.Periods
