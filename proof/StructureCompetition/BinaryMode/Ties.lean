module

public import StructureCompetition.BinaryMode.Squeeze

/-! The tie space is spanned by rows with singular value one. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k : ℕ} {T : Tensor m n} {D : Tensor k n}

def Tied (T : Tensor m n) (u : Vec m) : Prop := ‖u‖=1 ∧ ‖row T u‖^2=1

theorem offset_row_D (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    (v : Vec k) : offset T D (row D v)=0 := by
  apply ext_inner_right ℝ
  intro z
  have he : ⟪offset T D (row D v),z⟫=⟪row D v,offset T D z⟫ := offset_symm T D _ _
  refine he.trans ((row_inner D _ _).trans ?_)
  rw [omitted_fixed hn hm hw h,inner_zero_right]
  exact (inner_zero_left _).symm

theorem hidden_square (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    (v : Vec k) : ‖D (row D v)‖^2=‖row D v‖^2 := by
  have he := offset_sq T D (row D v)
  rw [offset_row_D hn hm hw h,killed_D hn hw h,norm_zero,inner_zero_left] at he
  linarith only [he]

theorem hidden_image (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    (z : Domain n) : ‖row D (D z)‖^2=‖D z‖^2 := by
  have e := offset_D hn hw h z
  rw [omitted_fixed hn hm hw h] at e
  have he := sub_eq_zero.mp e.symm
  exact (hidden_square hn hm hw h (D z)).symm.trans (by rw [he])

theorem chosen_image (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    {z : Domain n} (hz : offset T D z=0) :
    ‖row T (T z)‖^2=‖T z‖^2 := by
  have he := sub_eq_zero.mp ((offset_apply T D z).symm.trans hz)
  have hs := offset_sq T D z
  rw [hz,inner_zero_left] at hs
  have hg : ‖row T (T z)‖^2 + ‖row D (D z)‖^2=‖z‖^2 := by
    conv_rhs => rw [←he,norm_add_sq_real,row_orthogonal hn hw h,mul_zero,add_zero]
  linarith only [hg,hs,hidden_image hn hm hw h z]

theorem normalize_tied {A : Tensor m n} {u : Vec m}
    (hu : u≠0) (he : ‖row A u‖^2=‖u‖^2) :
    Tied A (‖u‖⁻¹ • u) := by
  refine ⟨normalized hu,?_⟩
  rw [row_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,he,←mul_pow,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu),one_pow]

theorem paired_ties (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    (hd : D≠0) : ∃ u v, Tied T u ∧ Tied D v := by
  obtain ⟨z,hz⟩ : ∃ z, D z≠0 := by
    by_contra! hh
    exact hd (ContinuousLinearMap.ext hh)
  have hv := normalize_tied hz (hidden_image hn hm hw h z)
  obtain ⟨u,hu,he⟩ := tie_exists hn hm hw h hv.1 hv.2
  exact ⟨u,_,⟨hu,he⟩,hv⟩

end
end StructureCompetition.BinaryMode
