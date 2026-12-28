module

public import LogRank.ReflectedScore

/-! Lower bound stable under arbitrary relative errors of
one quarter on all entries. The perturbed table may have
arbitrary rank and need not be symmetric. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open Paths
variable {d m : ℕ} {T : Potential X Y}

open LogRank.Positive PolygonXC

variable {P : Bits d → X → ℝ} {Q : Bits d → Y → ℝ}

variable {G : Matrix (Bits (m^2)) (Bits (m^2)) ℝ}

def Near (F G : Matrix X Y ℝ) := ∀ x y, 4*|G x y-F x y| ≤ F x y

theorem weighted_err {z f g : ℝ} (h : 4*|g-f| ≤ f) :
    4*z*f-|z| *f ≤ 4*z*g := by
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg z)
  have he := (neg_le_abs (z*(g-f)))
  rw [abs_mul] at he
  linarith

theorem cost_poly (q z : ℝ) :
    q*(16*q*z^2 - |z| *(4*q^2+2*z^2)) ≥ (13*q^2*z^2-2*q^4)-z^4 := by
  have hh := mul_nonneg (show 0 ≤ 2*q^2+z^2 by positivity) (sq_nonneg (q-|z|))
  rw [sub_sq,sq_abs] at hh
  linarith

theorem row_err (hm : 1 ≤ m) (hg : Near (exampleTable m) G) (x y : Bits (m^2)) :
    weightOf m*((13*(m:ℝ)^2*hits x y^2-2*m^4)-hits x y^4) ≤
      4*(m:ℝ)*((-hits x y)*G x y + (-hits x (reverseSigns y))*G x (reverseSigns y)) := by
  have h₁ := weighted_err (z := -hits x y) (hg x y)
  have h₂ := weighted_err (z := -hits x (reverseSigns y)) (hg x (reverseSigns y))
  simp only [exampleTable,Matrix.of_apply,shifted,reflect,neg_neg,abs_neg] at h₁ h₂
  have hh := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (Nat.cast_nonneg (α := ℝ) m)
  rw [reflect]
  have hq := mul_le_mul_of_nonneg_left
    (cost_poly m (hits x y)) (weight_pos hm).le
  linarith only [hh,hq]

theorem row_lower (hm : 1 ≤ m) (hg : Near (exampleTable m) G) (x : Bits (m^2)) :
    weightOf m*(m:ℝ)^3 ≤ avg (fair _) (fun y => (-hits x y)*G x y) := by
  have hh := avg_mono (fair_mass _) (row_err hm hg x)
  rw [avg_scale,avg_minus,avg_minus,avg_scale,hits_second,avg_const (fair_mass _),
    avg_scale,mirror (fun y => (-hits x y)*G x y),Nat.cast_pow] at hh
  have ht := mul_le_mul_of_nonneg_left (hits_fourth x) (weight_pos hm).le
  rw [Nat.cast_pow] at ht
  have hv : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  apply le_of_mul_le_mul_left _ hv
  linarith only [hh,ht]

theorem test_large (hm : 1 ≤ m) (hg : Near (exampleTable m) G) :
    weightOf m*(m:ℝ)^3 ≤ test G := by
  have h := avg_mono (fair_mass _) (row_lower hm hg)
  rwa [avg_const (fair_mass _)] at h

end LogRank.Saddle
