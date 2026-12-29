module

public import LogRank.TraceCoverTail
public import LogRank.SubspaceFrame

/-! Orthogonal compression is used only in a trace estimate. Neither the table nor any interpolation constraint is changed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

variable {W : Functions Z} (F : Frame W)

def coords (v : Z → ℝ) := F.Bᵀ *ᵥ v

def error (v : Z → ℝ) := v - F.op *ᵥ v

theorem split (u v : Z → ℝ) :
    coords F u ⬝ᵥ coords F v + error F u ⬝ᵥ error F v = u ⬝ᵥ v := by
  have h : coords F u ⬝ᵥ coords F v = (F.op *ᵥ u) ⬝ᵥ v := by
    rw [coords,coords,dotProduct_mulVec,← mulVec_transpose,transpose_transpose,mulVec_mulVec]
    rfl
  have hi : F.op * F.op = F.op := F.idem
  rw [h,error,error,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_mulVec u,← mulVec_transpose,F.trans,
    dotProduct_mulVec (F.op *ᵥ u),← mulVec_transpose,F.trans,mulVec_mulVec,hi]
  ring

theorem best (v w : Z → ℝ) (hw : w ∈ W) :
    error F v ⬝ᵥ error F v ≤ (v-w) ⬝ᵥ (v-w) := by
  have h : error F (v-w) = error F v := by
    rw [error,error,Matrix.mulVec_sub,F.fix hw]
    abel
  have he := split F (v-w) (v-w)
  rw [h] at he
  exact (le_add_of_nonneg_left (nn _)).trans_eq he

omit [Fintype X] in
theorem remainder (ht : 0 ≤ t) (z : X → Z → ℝ) :
    (base t z - base t (coords F ∘ z)).PosSemidef := by
  convert base_psd ht (error F ∘ z) using 1
  ext i j
  rw [Matrix.sub_apply,base_entry,base_entry,base_entry,← mul_sub]
  simp only [Function.comp_apply]
  exact congrArg (fun x : ℝ => t*x) (sub_eq_of_eq_add' (split F (z i) (z j)).symm)

omit [Fintype X] in
theorem center (z : X → Z → ℝ) (h : Z → ℝ) (t : ℝ) :
    kernel t (fun x => z x - h) = kernel t z := by
  ext i j
  simp only [kernel,of_apply,gauss,sub_sub_sub_cancel_right]

end LogRank.TraceCover
