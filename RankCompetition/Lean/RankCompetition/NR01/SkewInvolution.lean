module

public import RankCompetition.NR01.SkewSystem

/-!
The contraction and the two-coordinate skew form determine an invariant involution on the kernel of the output map.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Real
open RankCompetition.NR01.Odd.Gon
open scoped Classical
namespace RankCompetition.NR01.Skew

namespace System

variable {r : ℕ} {t : ℝ} (D : System t r) (a b : Vec r)

theorem gram :
    D.M a ⬝ᵥ D.M b + (D.L a).re * (D.L b).re + (D.L a).im * (D.L b).im = a ⬝ᵥ b := by
  have h := D.law a b
  have g := D.law b a
  rw [sub_dotProduct,dotProduct_add,dotProduct_add,form] at h g
  rw [dotProduct_comm (D.M b) (D.M a),dotProduct_comm (D.M b) a,
    dotProduct_comm b (D.M a),dotProduct_comm b a] at g
  linarith

theorem skew :
    D.M a ⬝ᵥ b - a ⬝ᵥ D.M b =
      t*((D.L a).im * (D.L b).re - (D.L a).re * (D.L b).im) := by
  have h := D.law a b
  rw [sub_dotProduct,dotProduct_add,dotProduct_add,form] at h
  linarith [D.gram a b]

theorem contraction : D.M a ⬝ᵥ D.M a ≤ a ⬝ᵥ a := by
  linarith [D.gram a a,mul_self_nonneg (D.L a).re,mul_self_nonneg (D.L a).im]

theorem exact_norm : D.M a ⬝ᵥ D.M a = a ⬝ᵥ a ↔ D.L a = 0 := by
  have h := D.gram a a
  constructor
  · intro g
    apply Complex.ext
    · rw [Complex.zero_re]
      nlinarith [sq_nonneg (D.L a).im]
    · rw [Complex.zero_im]
      nlinarith [sq_nonneg (D.L a).re]
  · intro g
    simpa [g] using h

/-- Off the two observed real coordinates the operator is an involution. -/
theorem involutive (ha : D.L a = 0) : D.M (D.M a) = a ∧ D.L (D.M a) = 0 := by
  have h := (D.exact_norm a).mpr ha
  have h' := D.skew a (D.M a)
  rw [ha,Complex.zero_re,Complex.zero_im] at h'
  have hn : 0 ≤ (D.M (D.M a) - a) ⬝ᵥ (D.M (D.M a) - a) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  have he : D.M (D.M a) = a := by
    apply sub_eq_zero.mp
    rw [← dotProduct_self_eq_zero]
    apply le_antisymm _ hn
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (D.M (D.M a)) a]
    linarith [D.contraction (D.M a)]
  exact ⟨he,(D.exact_norm (D.M a)).mp (by rw [he,h])⟩

theorem pole : D.M D.m = -D.m ∧ D.L D.m = 0 := by
  have hh := D.mass D.m
  rw [dotProduct_add] at hh
  have hn : 0 ≤ (D.M D.m + D.m) ⬝ᵥ (D.M D.m + D.m) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  have he : D.M D.m = -D.m := by
    apply eq_neg_of_add_eq_zero_left
    rw [← dotProduct_self_eq_zero]
    apply le_antisymm _ hn
    rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm (D.M D.m) D.m]
    linarith [D.contraction D.m]
  exact ⟨he,(D.exact_norm D.m).mp (by rw [he, neg_dotProduct, dotProduct_neg, neg_neg])⟩

end System

end RankCompetition.NR01.Skew
