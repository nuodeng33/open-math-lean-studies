module

public import LogRank.SkylarkSpan

/-! Capture a posterior list in a nested projection. Count precisely the dimension left after quotienting by the old directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Flint

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I J H Z : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype Z]
    {U : Matrix I J ℝ} {V : Matrix I H ℝ} {F : Matrix I I ℝ} {R : ℝ}

open Module

omit [Fintype H] in
theorem annihilate {X : Matrix I H ℝ} {B : Matrix I I ℝ}
    (h : B*X = 0) (y : I → ℝ) (hy : y ∈ Submodule.span ℝ (Set.range X.col)) :
    B *ᵥ y = 0 := by
  have he : Submodule.span ℝ (Set.range X.col) ≤ LinearMap.ker B.mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change B *ᵥ X.col i = 0
    exact congrArg (fun T : Matrix I H ℝ => T.col i) h
  exact he hy

omit [Fintype H] in
theorem supplement {A B : Matrix I I ℝ} (ha : PairBand.Ortho A) (he : B*A = A)
    (hv : B*V = V) :
    ∃ D : Matrix I I ℝ, PairBand.Ortho D ∧ A*D = 0 ∧ D*A = 0 ∧ B*D = D ∧
      D*V = V-A*V ∧ Angle.mass D = ((V-A*V).rank : ℝ) := by
  let X := V-A*V
  obtain ⟨Q⟩ := Angle.frameOfSpace (Submodule.span ℝ (Set.range X.col))
  have ha' : A * X = 0 := by
    unfold X
    rw [Matrix.mul_sub,← Matrix.mul_assoc,ha.sq,sub_self]
  have hb : (1-B) * X = 0 := by
    unfold X
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub B,hv,← Matrix.mul_assoc,he,sub_self]
  have h₁ : A * Q.op = 0 := by
    ext i j
    exact congrFun (annihilate ha' _ (Q.member j)) i
  have h₂ := congrArg Matrix.transpose h₁
  rw [transpose_mul,Q.trans,ha.symm,transpose_zero] at h₂
  refine ⟨Q.op,⟨Q.trans,Q.idem⟩,h₁,h₂,?_,?_,?_⟩
  · have hz : (1-B)*Q.op = 0 := by
      ext i j
      exact congrFun (annihilate hb _ (Q.member j)) i
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hz
    exact hz.symm
  · have hz : Q.op * (V-A*V) = V-A*V := by
      ext i j
      exact congrFun (Q.fix (Submodule.subset_span (Set.mem_range_self j))) i
    rwa [Matrix.mul_sub,← Matrix.mul_assoc,h₂,Matrix.zero_mul,sub_zero] at hz
  · rw [dim_frame_mass,← finrank_span_range_col]

end LogRank.Flint
