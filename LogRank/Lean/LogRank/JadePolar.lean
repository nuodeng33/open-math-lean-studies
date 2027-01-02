module

public import LogRank.JadeReplace
public import LogRank.JadeEqual

/-! Every finite symmetric product test on a real Hilbert ball attains its absolute maximum on one repeated input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Compression Square
open Fold (size size_nn size_sq ray ray_le ray_unit)
variable {I : Type} [Fintype I] {x y z v : I → ℝ} {M c : ℝ} {q : (I → ℝ) → ℝ}


variable {s : ℕ} {T : Type} [CommRing T] [Algebra ℝ T]

def value (A : (I → ℝ) →ₗ[ℝ] T) (F : T →ₗ[ℝ] ℝ) (x : Fin s → I → ℝ) :=
  |F (∏ a, A (x a))|

omit [Fintype I] in
theorem polar (A : (I → ℝ) →ₗ[ℝ] T) (F : T →ₗ[ℝ] ℝ) (p : T) (x y : I → ℝ) :
    4*|F (p*A x*A y)| ≤ |F (p*A (x+y)*A (x+y)) - F (p*A (x-y)*A (x-y))| := by
  rw [← map_sub,map_add A,map_sub A,show p*(A x+A y)*(A x+A y) - p*(A x-A y)*(A x-A y) =
    (4:ℝ) • (p*A x*A y) by rw [Algebra.smul_def,map_ofNat]; ring]
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]

theorem diagonalize (A : (I → ℝ) →ₗ[ℝ] T) (F : T →ₗ[ℝ] ℝ)
    (hg : Continuous (value (s := s) A F)) (hs : 1 ≤ s) :
    ∃ v : I → ℝ, en v ≤ 1 ∧
      ∀ x, (∀ a, en (x a) ≤ 1) → value (s := s) A F x ≤ |F ((A v)^s)| := by
  obtain ⟨x,hx,hb,ht⟩ := champion hg
  have eq (i j : Fin s) : x i = x j := by
    by_contra h
    have hn : i ≠ j := fun he => h (congrArg x he)
    let p := ∏ a ∈ others i j, A (x a)
    let q := fun w => F (p*A w*A w)
    have hc (r : ℝ) (w : I → ℝ) : q (r • w) = r^2*q w := by
      simp only [q,map_smul,mul_smul_comm,smul_mul_assoc,smul_eq_mul]
      ring
    have hq (w : I → ℝ) : value A F (replace x i j w) = |q w| := by
      rw [value,prod_replace hn]
    have he (w : I → ℝ) (hw : en w ≤ 1) (a : Fin s) : en (replace x i j w a) ≤ 1 := by
      unfold replace
      split
      · exact hw
      exact hx a
    have h₁ (w : I → ℝ) (hw : en w ≤ 1) : |q w| ≤ value A F x :=
      (hq w).symm.trans_le (hb _ (he w hw))
    have h₂ : 4*value A F x ≤ |q (x i+x j)-q (x i-x j)| := by
      rw [value,prod_pair hn]
      exact polar A F p _ _
    obtain ⟨w,hw,hqw,hl⟩ := coalesce (∑ a ∈ others i j, x a) h (hx _) (hx _)
      (abs_nonneg _) hc h₁ h₂
    have hz := ht _ (he w hw) ((hq w).trans hqw)
    rw [merit_replace hn,merit,sum_pair hn] at hz
    exact hl.not_ge hz
  let i : Fin s := ⟨0,hs⟩
  refine ⟨x i,hx i,fun y hy => (hb y hy).trans_eq ?_⟩
  have h : (fun a => A (x a)) = fun _ => A (x i) := funext fun a => congrArg A (eq a i)
  rw [value,h,prod_const,card_univ,Fintype.card_fin]

end LogRank.Jade
