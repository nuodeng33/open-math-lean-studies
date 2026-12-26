module

public import TR03.ReweightMinors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A rescaled projection from an explicit rank-one correction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Reweight
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P B D : Sq ι} {s a : ℝ}

def scale (i : ι) (s : ℝ) (j : ι) : ℝ := if j = i then Real.sqrt s else 1

theorem scale_sq (i : ι) (hs : 0 < s) :
    diagonal (scale i s) * diagonal (scale i s) =
      (1 : Sq ι) + (s-1) • Matrix.single i i 1 := by
  rw [diagonal_mul_diagonal]
  ext j k
  by_cases h : j = k
  · subst k
    by_cases he : j = i
    · subst j
      simp only [diagonal_apply_eq,scale,ite_true,Real.mul_self_sqrt hs.le,Matrix.add_apply,
        Matrix.one_apply_eq,Matrix.smul_apply,smul_eq_mul,Matrix.single_apply_same]
      ring
    simp [scale,he,Ne.symm he]
  have he : ¬ (i = j ∧ i = k) := fun hp => h (hp.1.symm.trans hp.2)
  simp [h,he]

theorem sandwich_single (A B : Sq ι) (i j k : ι) :
    (A * (Matrix.single i i 1 : Sq ι) * B) j k = A j i * B i k := by
  rw [Matrix.mul_apply]
  refine (sum_eq_single i ?_ ?_).trans ?_
  · intro t _ ht
    simp [ht]
  · simp
  · rw [Matrix.mul_single_apply_same,mul_one]

omit [DecidableEq ι] in
theorem rescale_projection (hD : Dᵀ = D) (hB : Bᵀ = B) (h₁ : P*B=B)
    (h₂ : B*(D*D)*P=P) :
    Projection (D*B*D) ∧ (D*B*D).trace = P.trace := by
  have h₃ : B*(D*D)*B=B := by
    calc
      _ = (B*(D*D)*P)*B := by rw [Matrix.mul_assoc _ P B,h₁]
      _ = B := by rw [h₂,h₁]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [transpose_mul,transpose_mul,hD,hB,Matrix.mul_assoc]
  · calc
      _ = D*(B*(D*D)*B)*D := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₃]
  rw [trace_mul_cycle,Matrix.trace_mul_comm]
  calc
    _ = (P*B*(D*D)).trace := by rw [h₁]
    _ = _ := by rw [Matrix.mul_assoc P B,Matrix.trace_mul_comm,h₂]

theorem correction (hp : Projection P) (i : ι) (hs : 0 < s)
    (ha : a * (1+(s-1)*P i i) = s-1) :
    let B := P - a • vecMulVec (P i) (P i)
    let D := diagonal (scale i s)
    Projection (D*B*D) ∧ (D*B*D).trace = P.trace := by
  let E : Sq ι := Matrix.single i i 1
  let U := vecMulVec (P i) (P i)
  have he : P*E*P=U := by
    ext j k
    rw [sandwich_single P P i j k,hp.pair j i]
    rfl
  have hu : U*P=U := by rw [← he,Matrix.mul_assoc,hp.idem]
  have hv : P*U=U := by rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,hp.idem]
  have hw : U*E*P=(P i i) • U := by
    ext j k
    rw [sandwich_single U P i j k,Matrix.smul_apply,smul_eq_mul]
    simp only [U,vecMulVec_apply]
    ring
  apply rescale_projection (P := P) (diagonal_transpose _)
  · rw [transpose_sub,transpose_smul,transpose_vecMulVec,hp.symm]
  · rw [Matrix.mul_sub,Matrix.mul_smul,hp.idem,hv]
  rw [scale_sq i hs,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,
    Matrix.smul_mul,Matrix.sub_mul,Matrix.smul_mul,hp.idem,hu,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.sub_mul,Matrix.smul_mul,he,hw]
  ext j k
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  linarith only [congrArg (fun z : ℝ => z * U j k) ha]

end TR03.Reweight
