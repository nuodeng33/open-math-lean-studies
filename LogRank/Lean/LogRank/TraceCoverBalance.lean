module

public import LogRank.TraceCoverCriterion

/-! On a true Boolean cube, each output coordinate can prescribe either bit. Only the failed requests for those bits are charged. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

abbrev Box (h : ℕ) := Fin h → Bool

def opposite (h : ℕ) : Box h ≃ Box h where
  toFun w := fun j => !(w j)
  invFun w := fun j => !(w j)
  left_inv _ := by funext; simp
  right_inv _ := by funext; simp

theorem half (i : Fin h) (e : Bool) :
    (∑ x : Box h, if x i = e then fair (Box h) x else 0) = 1/2 := by
  let g (x : Box h) := if x i = e then fair (Box h) x else (0:ℝ)
  have h₁ : (∑ x, g (opposite h x)) = ∑ x, g x :=
    Fintype.sum_equiv (opposite h) _ _ (fun x => rfl)
  have h₂ : (∑ x, g x) + ∑ x, g (opposite h x) = 1 := by
    rw [← sum_add_distrib,← (fair_law (Box h)).2]
    refine sum_congr rfl fun x _ => ?_
    cases he : x i <;> cases e <;> simp [g,fair,opposite,he]
  rw [h₁] at h₂
  change (∑ x, g x) = 1/2
  linarith

def misses (Q : Box h → Fin h → Prop) (e : Fin h → Bool) :=
  ∑ i, ∑ x : Box h, if x i = e i ∧ ¬ Q x i then fair (Box h) x else 0

def price (c : ℝ) (Q : Box h → Fin h → Prop) (i : Fin h) (x : Box h) :=
  if Q x i then c else 0

theorem side (Q : Box h → Fin h → Prop) (e : Fin h → Bool) (hn : 32 ≤ (1+4*c)^n) :
    sideLoss (fair (Box h)) readBit (price c Q) (fun i => signedBit (!(e i))) n ≤
      (h:ℝ)/32 + 31/16 * misses Q e := by
  let g (i : Fin h) (x : Box h) := if x i = e i then fair (Box h) x else 0
  have ht : ∑ i, ∑ x, g i x = (h:ℝ)/2 := by
    simp only [g,half,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [sideLoss,show (h:ℝ)/32=2*(∑ i, ∑ x, g i x)/32 by rw [ht];ring,
    misses]
  simp only [Finset.mul_sum, Finset.sum_div, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  refine sum_le_sum fun x _ => ?_
  have hh := (fair_law (Box h)).1 x
  have hs : readBit i x = signedBit (!(e i)) ↔ x i ≠ e i := by
    rw [readBit,signed_inj]
    cases x i <;> cases e i <;> decide
  by_cases he : x i = e i
  · by_cases hq : Q x i
    · simp only [g,hs,he,ne_eq,not_true_eq_false,hq,and_false,ite_true,ite_false,price,
        mul_zero,add_zero]
      linarith only [div_le_div_of_nonneg_left hh (by norm_num : (0:ℝ)<32) hn]
    simp [g,hs,he,hq,price]
    linarith
  simp [g,hs,he]

end LogRank.TraceCover
