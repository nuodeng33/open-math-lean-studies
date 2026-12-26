module

public import TR03.Moments
public import TR03.Schur
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An elementary decomposition of a real projection of trace two.
All coordinates of a zero row are retained throughout the inequality. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset

variable {ι : Type*} [Fintype ι] {P : Sq ι}

structure Projection (P : Sq ι) : Prop where
  symm : Pᵀ = P
  idem : P * P = P

namespace Projection

theorem psd (h : Projection P) : P.PosSemidef := by
  have hx := posSemidef_conjTranspose_mul_self P
  rwa [conjTranspose_eq_transpose_of_trivial,h.symm,h.idem] at hx

theorem pair (h : Projection P) (i j : ι) : P i j = P j i :=
  congrArg (fun M => M j i) h.symm

theorem row_sq (h : Projection P) (i : ι) : P i ⬝ᵥ P i = P i i := by
  have he : (P * Pᵀ) i i = P i i := by rw [h.symm,h.idem]
  exact he

theorem diag_nn (h : Projection P) (i : ι) : 0 ≤ P i i := by
  rw [← h.row_sq]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem zero (h : Projection P) (ht : P.trace = 0) : P = 0 := by
  have hd := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i => P i i)
    (fun j _ => h.diag_nn j)).mp ht
  ext i j
  have hz := (dotProduct_self_eq_zero.mp ((h.row_sq i).trans (hd i (mem_univ _))))
  exact congrFun hz j

theorem unit (h : Projection P) (ht : 0 < P.trace) :
    ∃ a : ι → ℝ, a ⬝ᵥ a = 1 ∧ P *ᵥ a = a := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < P i i := by
    by_contra! hh
    exact ht.not_ge (sum_nonpos fun i _ => hh i)
  have ht' : P *ᵥ P i = P i := by
    ext j
    have he : (P * Pᵀ) j i = P j i := by rw [h.symm,h.idem]
    exact he.trans (h.pair j i)
  refine ⟨(Real.sqrt (P i i))⁻¹ • P i,?_, by rw [mulVec_smul,ht']⟩
  rw [smul_dotProduct,dotProduct_smul,h.row_sq,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← pow_two,inv_pow,Real.sq_sqrt hi.le,inv_mul_cancel₀ hi.ne']

theorem peel (h : Projection P) (a : ι → ℝ) (ha : a ⬝ᵥ a = 1)
    (ha' : P *ᵥ a = a) :
    Projection (P - vecMulVec a a) ∧
    (P - vecMulVec a a).trace = P.trace-1 ∧ (P - vecMulVec a a) *ᵥ a = 0 := by
  have har : a ᵥ* P = a := by rw [← mulVec_transpose,h.symm,ha']
  refine ⟨⟨by rw [transpose_sub,h.symm,transpose_vecMulVec],?_⟩,?_,?_⟩
  · rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,h.idem,mul_vecMulVec,ha',
      vecMulVec_mul_vecMulVec,ha,one_smul,vecMulVec_mul,har,sub_self,sub_zero]
  · rw [trace_sub,trace_vecMulVec,ha]
  · rw [sub_mulVec,ha',vecMulVec_mulVec,ha]
    simp

theorem decompose (h : Projection P) (ht : P.trace = 2) :
    ∃ a b : ι → ℝ, a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = 0 ∧
      P = vecMulVec a a + vecMulVec b b := by
  obtain ⟨a,ha,hpa⟩ := h.unit (by linarith)
  obtain ⟨hR,htR,hz⟩ := h.peel a ha hpa
  obtain ⟨b,hb,hrb⟩ := hR.unit (by linarith)
  obtain ⟨hS,htS,_⟩ := hR.peel b hb hrb
  refine ⟨a,b,ha,hb,?_,?_⟩
  · have hz' : a ᵥ* (P - vecMulVec a a) = 0 := by rw [← mulVec_transpose,hR.symm,hz]
    rw [← hrb,dotProduct_mulVec,hz',zero_dotProduct]
  · have he := sub_eq_zero.mp (hS.zero (by linarith))
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

def pairArea (P : Sq ι) (i j : ι) := P i i * P j j - P i j * P j i

theorem layers_two (h : Projection P) (ht : P.trace = 2) :
    3 * (∑ i, P i i ^ 2) ≤
      2 * (Fintype.card ι : ℝ) * ∑ i, ∑ j, pairArea P i j ^ 2 := by
  obtain ⟨a,b,ha,hb,hab,hP⟩ := h.decompose ht
  have hd (i : ι) : P i i = a i^2+b i^2 := by rw [hP]; simp [pow_two,vecMulVec_apply]
  have he (i j : ι) : pairArea P i j ^ 2 = (a i*b j-a j*b i)^4 := by
    unfold pairArea
    rw [hP]
    simp only [Matrix.add_apply,vecMulVec_apply]
    ring
  simp only [he,hd]
  rw [← card_univ]
  exact area_fourth univ a b (by simpa only [pow_two,dotProduct] using ha)
    (by simpa only [pow_two,dotProduct] using hb) hab

end Projection
end TR03
