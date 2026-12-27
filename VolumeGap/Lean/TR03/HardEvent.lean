module

public import TR03.HardDelete
public import TR03.HardNoise
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! One open event for all real coefficient matrices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α] {F D : Sq α}
  {Y : Matrix ι κ ℝ} {δ : ℝ} {p : ℕ}

def poor (D : Sq α) (Y : Matrix ι κ ℝ) (Z : Matrix α κ ℝ) : Prop :=
  ∃ B : Matrix κ ι ℝ, ((1-Y*B)ᵀ * (1-Y*B)).trace < 1/4 ∧
    noise D (Z*B) < Fintype.card κ

omit [DecidableEq α] [DecidableEq κ] in
theorem open_poor (D : Sq α) :
    IsOpen {z : Matrix ι κ ℝ × Matrix α κ ℝ | poor D z.1 z.2} := by
  unfold poor
  rw [Set.ofPred_exists]
  apply isOpen_iUnion
  intro B
  have hc : Continuous (fun z : Matrix ι κ ℝ × Matrix α κ ℝ => 1-z.1*B) :=
    continuous_const.sub (continuous_fst.matrix_mul continuous_const)
  have hd : Continuous (fun z : Matrix ι κ ℝ × Matrix α κ ℝ => z.2*B) :=
    continuous_snd.matrix_mul continuous_const
  exact (isOpen_lt ((hc.matrix_transpose.matrix_mul hc).matrix_trace) continuous_const).inter
    (isOpen_lt (((hd.matrix_transpose.matrix_mul continuous_const).matrix_mul hd).matrix_trace)
      continuous_const)

omit [DecidableEq κ] [DecidableEq α] in
theorem poor_full {Z : Matrix α κ ℝ} (h : poor D Y Z) : (Y*Yᵀ).PosDef := by
  obtain ⟨B,h,_⟩ := h
  exact full_head h.le

omit [DecidableEq κ] [DecidableEq α] in
theorem poor_noise {Z W : Matrix α κ ℝ} (hf : F.PosSemidef) (hd : (D-F).PosSemidef)
    (hw : F * W = 0) (h : poor D Y (Z * rowProj Y + W)) :
    noise F (Z * lift Y) < 4 * Fintype.card κ := by
  obtain ⟨B,he,hh⟩ := h
  refine (noise_fit hf _ _ he.le).trans_lt ?_
  apply mul_lt_mul_of_pos_left _ (show (0:ℝ) < 4 by norm_num)
  refine lt_of_le_of_lt ?_ ((noise_mono hd _).trans_lt hh)
  rw [Matrix.add_mul,noise_drop hf _ _ (by rw [← Matrix.mul_assoc,hw,Matrix.zero_mul]),rowProj]
  simp only [Matrix.mul_assoc,le_refl]

omit [DecidableEq κ] in
theorem poor_test {Z W : Matrix α κ ℝ} (hf : F.PosSemidef) (hd : (D-F).PosSemidef)
    (hw : F * W = 0) (h : poor D Y (Z * rowProj Y + W))
    (w : Window (Fintype.card ι) (Fintype.card κ) p) :
    (F * Z * test Y (scale (Fintype.card κ) p) * Zᵀ).trace < 4*(p:ℝ)^2 := by
  have hu := noise_test hf Z (poor_full h) w.scale_pos
  refine hu.trans_lt ((mul_lt_mul_of_pos_left (poor_noise hf hd hw h) w.scale_pos).trans_eq ?_)
  have hk : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast w.size
  unfold scale
  field_simp

end TR03.Hard
