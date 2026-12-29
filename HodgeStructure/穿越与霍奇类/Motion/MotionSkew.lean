import MotionFrame

noncomputable section
namespace PeriodMotion
open Matrix Finset

theorem rightZero : Γ 0 * rot = Γ 1 := by
  rw [rot,mul_neg,←mul_assoc,square0,neg_one_mul,neg_neg]

theorem rightOne : Γ 1 * rot = -Γ 0 := by
  rw [rot,mul_neg,←mul_assoc,anticomm (i:=1) (j:=0) (by decide),neg_mul,neg_neg,
    mul_assoc,square1,mul_neg_one]

theorem otherRot {i : Idx} (h : 2 ≤ i.val) : Γ i * rot = rot * Γ i := by
  have hp : i ≠ 0 := by intro e;rw [e] at h;exact (by decide : ¬(2 ≤ (0:Idx).val)) h
  have hq : i ≠ 1 := by intro e;rw [e] at h;exact (by decide : ¬(2 ≤ (1:Idx).val)) h
  rw [rot,mul_neg,neg_mul,←mul_assoc,anticomm hp,neg_mul,neg_neg,mul_assoc,
    anticomm hq,mul_neg,mul_assoc]

theorem alternating (i : Idx) : (Γ i * rot)ᵀ = -(Γ i * rot) := by
  by_cases h : i.val < 2
  · have ho : i = 0 ∨ i = 1 := by
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rcases ho with rfl | rfl
    · rw [rightZero,transposeTable,show eps 1 = -1 from rfl,neg_one_smul]
    · rw [rightOne,transpose_neg,transposeTable,show eps 0 = -1 from rfl,neg_one_smul]
  · rw [transpose_mul,skewRot,transposeTable,eps,ite_eq_right h,one_smul,neg_mul,
      otherRot (le_of_not_gt h)]

def action (x : Idx → ℚ) : Table := ∑ i, x i • Γ i
def form (a : ℚ) (x : Idx → ℚ) : Table := (a • (1:Table) + action x) * rot

theorem skewForm (a : ℚ) (x : Idx → ℚ) : (form a x)ᵀ = -form a x := by
  rw [form,add_mul,smul_mul_assoc,one_mul,transpose_add,transpose_smul,
    skewRot,smul_neg,neg_add,action,Finset.sum_mul,Matrix.transpose_sum]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [smul_mul_assoc,transpose_smul,alternating,smul_neg]

end PeriodMotion
