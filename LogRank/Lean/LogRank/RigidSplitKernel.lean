module

public import LogRank.RigidSplitCode
public import LogRank.RowCodes
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! The quadratic deficit bounds the dimension of all relations
created by squaring actual columns in coordinates of a true basis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers.Split

open Finset Matrix Module

variable {X Y : Type} {s : ℕ} {v : Fin s → X → ℝ} {f : X → Y → Bool}

def deficiency (f : X → Y → Bool) : ℕ :=
  1 + (Paths.signed f).rank.choose 2 - finrank ℝ (Halo.degree f 2)

def synthesis (v : Fin s → X → ℝ) : Matrix X (Fin s) ℝ := (Matrix.of v)ᵀ

theorem synth_single (v : Fin s → X → ℝ) (i : Fin s) (t : ℝ) :
    synthesis v *ᵥ Pi.single i t = t • v i := by
  ext x
  rw [mulVec_single]
  exact mul_comm (v i x) t

theorem synth_sum (v : Fin s → X → ℝ) (b : Fin s → ℝ) :
    synthesis v *ᵥ b = ∑ i, b i • v i := by
  ext x
  simp only [synthesis,mulVec,dotProduct,transpose_apply,Matrix.of_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

def realize (v : Fin s → X → ℝ) : Matrix X (Slot s) ℝ :=
  (Matrix.of (eval v))ᵀ

theorem relation_ker (hv : ∀ i, v i * v i = 1) {b : Fin s → ℝ}
    (hb : (synthesis v *ᵥ b) * (synthesis v *ᵥ b) = 1) :
    relation b ∈ LinearMap.ker (realize v).mulVecLin := by
  have hc (i j : Fin s) : realize v *ᵥ Pi.single (slot i j) 1 = v i * v j := by
    rw [mulVec_single_one]
    exact eval_slot hv _ _
  have hn : realize v *ᵥ Pi.single none 1 = 1 := mulVec_single_one _ _
  rw [LinearMap.mem_ker,mulVecLin_apply,relation,mulVec_sub,hn]
  simp only [mulVec_sum,mulVec_smul,hc]
  rw [sub_eq_zero,← hb,synth_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,mul_smul_comm,smul_smul,mul_comm]

theorem products_le_range (hv : ∀ i, v i * v i = 1)
    (hc : Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range (Paths.signed f).col)) :
    Halo.degree f 2 ≤ LinearMap.range (realize v).mulVecLin := by
  have base (y : Y) : (Paths.signed f).col y ∈ Submodule.span ℝ (Set.range v) := by
    rw [hc]
    exact Submodule.subset_span (Set.mem_range_self _)
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  have he : (fun x => ∏ i : Fin 2, Paths.signed f x (w i)) =
      (Paths.signed f).col (w 0) * (Paths.signed f).col (w 1) := by
    ext x
    exact Fin.prod_univ_two (fun i => Paths.signed f x (w i))
  change (fun x => ∏ i : Fin 2, Paths.signed f x (w i)) ∈ _
  rw [he]
  apply Halo.mul_span (base (w 1))
  intro j
  rw [mul_comm]
  apply Halo.mul_span (base (w 0))
  intro i
  refine ⟨Pi.single (slot j i) 1,?_⟩
  rw [mulVecLin_apply,mulVec_single_one]
  exact eval_slot hv j i

theorem kernel_dim [Fintype X] (hv : ∀ i, v i * v i = 1)
    (hc : Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range (Paths.signed f).col)) :
    finrank ℝ (LinearMap.ker (realize v).mulVecLin) ≤
      1 + s.choose 2 - finrank ℝ (Halo.degree f 2) := by
  have ht := Submodule.finrank_mono (products_le_range hv hc)
  have hh := (realize v).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,slot_count] at hh
  omega

end LogRank.Layers.Split
