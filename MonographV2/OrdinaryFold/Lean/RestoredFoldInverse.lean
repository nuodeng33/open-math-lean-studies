import FoldRegular
import StructureCompetition.IsolatedGaps.LocalChart
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Restoring the leading coefficient, translation and signed dilation
gives three independent directions in the ordinary coefficient space. -/
namespace StructureCompetition.IsolatedGaps.BasicChart
open Polynomial Filter Topology
open StructureCompetition.PencilSelection (translated_row)
open scoped Polynomial
noncomputable section

abbrev RawInput (l : Level) := ℝ × ℝ × ℝ × Space l

def restore (l : Level) (x : RawInput l) : ℝ[X] :=
  C x.1 * taylor x.2.1 (dilate l.degree x.2.2.1 (encode l 1 x.2.2.2))

def packRaw (l : Level) (x : RawInput l) :=
  coordinates (l.degree+1) (restore l x)

def unpackRaw (l : Level) (y : VectorAt l.degree) : RawInput l :=
  ((make y).coeff l.degree,-offset l.degree (make y),
    (root3 (betaRow l.degree (make y)))⁻¹,localData l y)

variable {l : Level} (x : RawInput l)

theorem read_degree (ha : x.1 ≠ 0) (hs : x.2.2.1 ≠ 0) :
    (restore l x).natDegree = l.degree := by
  rw [restore,natDegree_C_mul ha,natDegree_taylor,dilate_degree _ hs,(encode_head l 1 _).degree]

theorem restore_top (hs : x.2.2.1 ≠ 0) :
    (restore l x).coeff l.degree = x.1 := by
  have h := (dilate_degree l.degree hs _).trans (encode_head l 1 x.2.2.2).degree
  rw [restore,coeff_C_mul,translate_top h.le,dilate,coeff_C_mul,scale_coeff,
    (encode_head l 1 _).top,mul_one,inv_mul_cancel₀ (pow_ne_zero _ hs),mul_one]

theorem restore_offset (ha : x.1 ≠ 0) (hs : x.2.2.1 ≠ 0) :
    offset l.degree (restore l x) = -x.2.1 := by
  have hp := l.degree_pos
  have hn : (l.degree:ℝ) ≠ 0 := by positivity
  have h := (dilate_degree l.degree hs _).trans (encode_head l 1 x.2.2.2).degree
  rw [offset,restore_top x hs,restore,coeff_C_mul,translate_next h.le (by omega),
    dilate_row _ hs _ (by omega),(encode_head l 1 _).center,zero_div,zero_add,
    dilate,coeff_C_mul,scale_coeff,(encode_head l 1 _).top,mul_one,
    inv_mul_cancel₀ (pow_ne_zero _ hs),div_eq_iff (mul_ne_zero hn ha)]
  ring

theorem restore_center (ha : x.1 ≠ 0) (hs : x.2.2.1 ≠ 0) :
    centered l.degree (restore l x) =
      dilate l.degree x.2.2.1 (encode l 1 x.2.2.2) := by
  rw [centered,restore_top x hs,restore_offset x ha hs,restore,taylor_mul,taylor_C,
    taylor_taylor,neg_add_cancel,taylor_zero,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]

theorem restore_root (ha : x.1 ≠ 0) (hs : x.2.2.1 ≠ 0) :
    root3 (betaRow l.degree (restore l x)) = x.2.2.1⁻¹ := by
  have := l.degree_pos
  rw [betaRow,restore_center x ha hs,dilate_row _ hs _ (by omega),
    (encode_head l 1 _).2.2.1,one_div,← inv_pow,root3_cube]

lemma dilate_cancel {s : ℝ} (hs : s ≠ 0) (n : ℕ) (p : ℝ[X]) :
    dilate n (s⁻¹) (dilate n s p) = p := by
  ext i
  simp only [dilate,coeff_C_mul,scale_coeff,inv_pow,inv_inv]
  field_simp

theorem unpack_pack (ha : x.1 ≠ 0) (hs : x.2.2.1 ≠ 0) :
    unpackRaw l (packRaw l x) = x := by
  have hm : make (packRaw l x) = restore l x := make_inv (by rw [read_degree x ha hs]; omega)
  rw [unpackRaw,hm,restore_top x hs,restore_offset x ha hs,neg_neg,
    restore_root x ha hs,inv_inv,localData,hm,canonical,restore_root x ha hs,
    restore_center x ha hs,dilate_cancel hs,decode_encode]

end
end StructureCompetition.IsolatedGaps.BasicChart
