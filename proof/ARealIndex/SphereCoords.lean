module

public import ARealIndex.ActualSimple
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric
noncomputable section

variable (d : Input ℝ)

def center : ℝ := d.middle/(2*d.T)
def eta : ℝ := d.disc/(4*|d.T|)

def S (u w : ℝ) : ℝ := (u+w)/Real.sqrt 2
def D (u w : ℝ) : ℝ := (u-w)/Real.sqrt 2

def X (u w : ℝ) : ℝ := if 0 < d.T then S u w else D u w
def Y (u w : ℝ) : ℝ := if 0 < d.T then D u w else S u w
def Z (l : ℝ) : ℝ := Real.sqrt |d.T| *(l-center d)

def invU (x y : ℝ) : ℝ := (x+y)/Real.sqrt 2
def invW (x y : ℝ) : ℝ := (if 0 < d.T then x-y else y-x)/Real.sqrt 2
def invL (z : ℝ) : ℝ := z/Real.sqrt |d.T|+center d

theorem sqrt_two_sq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
theorem sqrt_two_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))

theorem square_SD (u w : ℝ) : (S u w)^2-(D u w)^2=2*u*w := by
  unfold S D
  field_simp [sqrt_two_ne]
  linear_combination -(2*u*w)*sqrt_two_sq

theorem standard_equation (ht : d.T ≠ 0) (u w l : ℝ) :
    X d u w^2-Y d u w^2-Z d l^2 =
      (if 0 < d.T then d.constraint u w l else -d.constraint u w l)-eta d := by
  have hsq := Real.sq_sqrt (abs_nonneg d.T)
  have hsd := square_SD u w
  by_cases H : 0 < d.T
  · rw [abs_of_pos H] at hsq
    simp only [X,Y,Z,ite_eq_left H,mul_pow,abs_of_pos H,hsq,eta,center,Input.constraint,Input.conic,Input.disc]
    rw [hsd]
    field_simp
    ring
  · have H' : d.T < 0 := lt_of_le_of_ne (le_of_not_gt H) ht
    rw [abs_of_neg H'] at hsq
    simp only [X,Y,Z,ite_eq_right H,mul_pow,abs_of_neg H',hsq,eta,center,Input.constraint,Input.conic,Input.disc]
    rw [show D u w^2-S u w^2= -(2*u*w) by linarith]
    field_simp
    ring

theorem inv_coordinates (ht : d.T ≠ 0) (x y z : ℝ) :
    X d (invU x y) (invW d x y)=x ∧
    Y d (invU x y) (invW d x y)=y ∧
    Z d (invL d z)=z := by
  have hs := Real.sqrt_ne_zero'.2 (abs_pos.mpr ht)
  constructor
  · unfold X invU invW S D
    split <;> field_simp [sqrt_two_ne] <;> rw [sqrt_two_sq] <;> ring
  constructor
  · unfold Y invU invW S D
    split <;> field_simp [sqrt_two_ne] <;> rw [sqrt_two_sq] <;> ring
  · unfold Z invL
    field_simp [hs]
    ring

theorem from_standard (ht : d.T ≠ 0) (x y z : ℝ)
    (h : x^2-y^2-z^2= -eta d) :
    d.constraint (invU x y) (invW d x y) (invL d z)=0 := by
  have H := standard_equation d ht (invU x y) (invW d x y) (invL d z)
  obtain ⟨Hx,Hy,Hz⟩ := inv_coordinates d ht x y z
  rw [Hx,Hy,Hz,h] at H
  split at H <;> linarith

def endX (σ R : ℝ) : ℝ := σ*Real.sqrt ((R^2-eta d)/2)
def endρ (R : ℝ) : ℝ := Real.sqrt ((R^2+eta d)/2)
def endY (R θ : ℝ) : ℝ := endρ d R*Real.cos θ
def endZ (R θ : ℝ) : ℝ := endρ d R*Real.sin θ

theorem sphere_and_model (σ R θ : ℝ) (hσ : σ^2=1) (hR : |eta d| < R^2) :
    endX d σ R^2+endY d R θ^2+endZ d R θ^2=R^2 ∧
    endX d σ R^2-endY d R θ^2-endZ d R θ^2= -eta d := by
  have h1 : 0 ≤ (R^2-eta d)/2 := by linarith [le_abs_self (eta d)]
  have h2 : 0 ≤ (R^2+eta d)/2 := by linarith [neg_abs_le (eta d)]
  have hsin := Real.sin_sq_add_cos_sq θ
  have hs : endX d σ R^2=(R^2-eta d)/2 := by
    unfold endX; rw [mul_pow,hσ,Real.sq_sqrt h1,one_mul]
  have hyz : endY d R θ^2+endZ d R θ^2=(R^2+eta d)/2 := by
    unfold endY endZ endρ
    rw [mul_pow,mul_pow,Real.sq_sqrt h2]
    linear_combination ((R^2+eta d)/2)*hsin
  constructor <;> linarith

theorem end_on_surface (ht : d.T ≠ 0) (σ R θ : ℝ) (hσ : σ^2=1)
    (hR : |eta d| < R^2) :
    d.constraint (invU (endX d σ R) (endY d R θ))
      (invW d (endX d σ R) (endY d R θ)) (invL d (endZ d R θ))=0 :=
  from_standard d ht _ _ _ (sphere_and_model d σ R θ hσ hR).2

end
end MultiplicationBudget.ARealIndex.Sphere
