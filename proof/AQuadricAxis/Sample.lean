module

public import AQuadricAxis.System
public import AQuadricResultant.SampleMain

/-! Nonemptiness of the explicit axis-coprimality conditions at the same
concrete rational sample. No general openness assertion is made here. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricAxis
open Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem coprime_of_no_common_root (p q : K[X])
    (h : ∀ l : K, p.eval l = 0 → q.eval l ≠ 0) : IsCoprime p q := by
  classical
  rw [←gcd_isUnit_iff,isUnit_iff_degree_eq_zero]
  by_contra hd
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_root _ hd
  have hv := dvd_iff_isRoot.mpr hl
  exact h l (dvd_iff_isRoot.mp (hv.trans (gcd_dvd_left p q)))
    (dvd_iff_isRoot.mp (hv.trans (gcd_dvd_right p q)))

variable (K) [CharZero K]
open AQuadricResultant
open AResultant.SampleAxes

theorem sample_u_axis_coprime :
    IsCoprime (sampleInput K).resultantPencil.c (uResultant (sampleInput K).resultantPencil) := by
  apply coprime_of_no_common_root
  intro l hc hr
  have hc0 : l^2+2 = 0 := by
    rw [(sampleInput K).pencil_c_eval, SampleInput.conic_eq] at hc
    simpa [div_eq_zero_iff] using hc
  have hk : (sampleInput K).resultantPencil.κ ≠ 0 := by norm_num [sampleInput, AQuadric.Input.resultantPencil]
  obtain ⟨w,hf,hg⟩ := (uResultant_eval_iff _ hk _).1 hr
  have he1 : A l+2*w^2 = 0 := by
    rw [uF_eval,SampleInput.pencil_eq] at hf
    simpa [expectedSample,A,eval_add,eval_mul,eval_pow] using hf
  have he2 : l*A l+B l*w+Ap l*w^2 = 0 := by
    rw [uG_eval,SampleInput.pencil_eq] at hg
    simp [expectedSample,derivative_add,derivative_sub,derivative_mul,derivative_pow,
      eval_add,eval_sub,eval_mul,eval_pow] at hg
    unfold A B Ap
    linear_combination hg
  exact u_axis_impossible _ _ hc0 he1 he2

theorem sample_w_axis_coprime :
    IsCoprime (sampleInput K).resultantPencil.c (wResultant (sampleInput K).resultantPencil) := by
  apply coprime_of_no_common_root
  intro l hc hr
  have hc0 : l^2+2 = 0 := by
    rw [(sampleInput K).pencil_c_eval, SampleInput.conic_eq] at hc
    simpa [div_eq_zero_iff] using hc
  have ha : (sampleInput K).resultantPencil.axis ≠ 0 := by
    rw [SampleInput.pencil_eq]
    norm_num [expectedSample]
  obtain ⟨u,hf,hg⟩ := (wResultant_eval_iff _ ha _).1 hr
  have he1 : A l+4*l*u-2*u^2 = 0 := by
    rw [wF_eval,SampleInput.pencil_eq] at hf
    simp [expectedSample,eval_add,eval_mul,eval_pow] at hf
    unfold A
    linear_combination hf
  have he2 : l*A l+B l*u+(Ap l-2*l)*u^2+2*u^3 = 0 := by
    rw [wG_eval,SampleInput.pencil_eq] at hg
    simp [expectedSample,derivative_add,derivative_sub,derivative_mul,derivative_pow,
      eval_add,eval_sub,eval_mul,eval_pow] at hg
    unfold A B Ap
    linear_combination hg
  exact w_axis_impossible _ _ hc0 he1 he2

end
end MultiplicationBudget.AQuadricAxis
