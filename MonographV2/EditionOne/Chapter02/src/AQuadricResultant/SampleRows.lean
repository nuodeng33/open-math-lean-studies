module

public import AQuadricResultant.SampleInput
public import AQuadricResultant.System
public import Mathlib.Tactic.LinearCombination

/-! The two axis necessities from the actual original residual equations at sampleInput.
Their arithmetic impossibility is a separate certificate. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricResultant.SampleInput
open AQuadric
open Polynomial
open scoped Classical
noncomputable section

variable (K : Type*) [Field K] [CharZero K]

variable {K} in
def A (l : K) := l^3+6*l
variable {K} in
def B (l : K) := -4*l^3-20*l
variable {K} in
def Ap (l : K) := 3*l^2+6

theorem conic_eq (l : K) : (sampleInput K).conic l = l^2+2 := by
  rw [Input.conic, T, middle, offset]
  ring

theorem Gu_eq (u w l g : K) :
    (sampleInput K).Gu ⟨u,w,l,g⟩ =
      A l + 4*l*u-2*u^2-4*u*w+(-2*l^2-8)*w+2*g*w := by
  simp only [Input.Gu, Input.du, q, axis, mixed, T, cULW, cULL, cUU, cUW, cUL, rU]
  norm_num [sampleInput, A]
  ring

theorem Gw_eq (u w l g : K) :
    (sampleInput K).Gw ⟨u,w,l,g⟩ =
      A l+2*w^2-2*u^2+(-2*l^2-8)*u+2*g*u := by
  simp only [Input.Gw, Input.dw, p, mixed, cULW, cWLL, cUW, cWL, rW]
  norm_num [sampleInput, A]
  ring

theorem Gl_eq (u w l g : K) :
    (sampleInput K).Gl ⟨u,w,l,g⟩ =
      Ap l*(u+w)-2*A l-4*l*u*w+2*u^2-2*g*l := by
  simp only [Input.Gl, Input.dl, p, q, T, cULW, cULL, cWLL, cLLL,
    cUL, cWL, cLL, rL, Input.normal, middle]
  norm_num [sampleInput, A, Ap]
  ring

theorem sample_grad_zero (x : Point K) (hs : (sampleInput K).system x) :
    (sampleInput K).E0 x = 0 ∧ (sampleInput K).Gu x = 0 ∧
    (sampleInput K).Gw x = 0 ∧ (sampleInput K).Gl x = 0 := by
  have hk : (sampleInput K).κ ≠ 0 := by norm_num [sampleInput]
  exact ((sampleInput K).high_iff x hk).1 (((sampleInput K).high_system x hk).2 hs)

theorem u_axis_necessary (w l g : K) (hs : (sampleInput K).system ⟨0,w,l,g⟩) :
    l^2+2 = 0 ∧ A l+2*w^2 = 0 ∧ l*A l+B l*w+Ap l*w^2 = 0 := by
  obtain ⟨h0,hu,hw,hl⟩ := sample_grad_zero K _ hs
  have hc : l^2+2 = 0 := by
    simp [Input.E0, Input.constraint, conic_eq] at h0
    linear_combination -h0
  rw [Gu_eq] at hu
  rw [Gw_eq] at hw
  rw [Gl_eq] at hl
  simp at hu hw hl
  refine ⟨hc,hw,?_⟩
  simp only [A,B,Ap] at hu hl ⊢
  linear_combination l*hu+w*hl

theorem w_axis_necessary (u l g : K) (hs : (sampleInput K).system ⟨u,0,l,g⟩) :
    l^2+2 = 0 ∧ A l+4*l*u-2*u^2 = 0 ∧
      l*A l+B l*u+(Ap l-2*l)*u^2+2*u^3 = 0 := by
  obtain ⟨h0,hu,hw,hl⟩ := sample_grad_zero K _ hs
  have hc : l^2+2 = 0 := by
    simp [Input.E0, Input.constraint, conic_eq] at h0
    linear_combination -h0
  rw [Gu_eq] at hu
  rw [Gw_eq] at hw
  rw [Gl_eq] at hl
  simp at hu hw hl
  refine ⟨hc,hu,?_⟩
  simp only [A,B,Ap] at hw hl ⊢
  linear_combination l*hw+u*hl

theorem sample_open_of_axis_impossible
    (hU : ∀ l w : K, l^2+2 = 0 → A l+2*w^2 = 0 → l*A l+B l*w+Ap l*w^2 = 0 → False)
    (hW : ∀ l u : K, l^2+2 = 0 → A l+4*l*u-2*u^2 = 0 →
      l*A l+B l*u+(Ap l-2*l)*u^2+2*u^3 = 0 → False)
    (x : Point K) (hs : (sampleInput K).system x) :
    (sampleInput K).conic x.l ≠ 0 := by
  intro hc
  have he := (sample_grad_zero K x hs).1
  have huw : x.u*x.w = 0 := by
    simp only [Input.E0, Input.constraint, hc, sub_zero, mul_assoc] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  rcases mul_eq_zero.mp huw with hu | hw
  · have h : (sampleInput K).system ⟨0,x.w,x.l,x.g⟩ := by
      rw [← hu]
      exact hs
    obtain ⟨h0,h1,h2⟩ := u_axis_necessary K _ _ _ h
    exact hU _ _ h0 h1 h2
  · have h : (sampleInput K).system ⟨x.u,0,x.l,x.g⟩ := by
      rw [← hw]
      exact hs
    obtain ⟨h0,h1,h2⟩ := w_axis_necessary K _ _ _ h
    exact hW _ _ h0 h1 h2

/-- If the two axis certificates are discharged, every sample solution is already
in the open chart. Thus no points are lost by taking c(l) ≠ 0. -/
def allOpenEquiv
    (hop : ∀ x : Point K, (sampleInput K).system x → (sampleInput K).conic x.l ≠ 0) :
    {x : Point K // (sampleInput K).system x} ≃ (sampleInput K).openSystemSolutions where
  toFun x := ⟨x.val,x.property,hop x.val x.property⟩
  invFun x := ⟨x.val,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl


end
end MultiplicationBudget.AQuadricResultant.SampleInput
