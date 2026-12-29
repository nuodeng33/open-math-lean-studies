module

public import LogRank.SpectrumUniform
public import LogRank.SignalTree

/-! An error-tolerant rectangle estimate using two arbitrary scores of bounded positive rectangle cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spectrum

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Volume Angle Real Erasure
variable {s j a z : ℕ} {B' L δ : ℝ} {f : X → Y → Bool}

open LogRank.Positive

variable [Fintype X] [Fintype Y] {g : X → Y → Bool}

def weight (f : X → Y → Bool) (s b : ℕ) (w : Bool) (x : X) (y : Y) : ℝ :=
  ((b:ℝ)+1)-s*(if f x y = w then 0 else 1)

omit [Fintype X] [Fintype Y] in
theorem weight_sum (f : X → Y → Bool) (s b : ℕ) (w : Bool) (A : Finset X) (D : Finset Y) :
    box (weight f s b w) A D = ((b:ℝ)+1)*(A.card*D.card)-s*(misses f A D w:ℝ) := by
  simp only [box,weight,miss_total,mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

def scores (f : X → Y → Bool) (s b : ℕ) (P : Bool → X → Y → ℝ) :=
  box (P true * weight f s b true) univ univ + box (P false * weight f s b false) univ univ

theorem credit (f g : X → Y → Bool) (s b : ℕ) :
    scores f s b (Signal.yes g) =
      ((b:ℝ)+1)*(Fintype.card X*Fintype.card Y)-s*(changes f g:ℝ) := by
  have hh : (changes f g:ℝ) = ∑ x, ∑ y, if f x y = g x y then (0:ℝ) else 1 := by
    rw [changes,card_filter,Nat.cast_sum,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases he : f i j = g i j <;> simp [he]
  have ht : scores f s b (Signal.yes g) =
      ∑ x, ∑ y, (((b:ℝ)+1)-s*(if f x y = g x y then 0 else 1)) := by
    simp only [scores,box,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    cases he : g i j <;> simp [Signal.yes,weight,he]
  rw [ht,hh]
  simp only [mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem give_credit (h : s*changes f g ≤ b*(Fintype.card X*Fintype.card Y)) :
    (Fintype.card X:ℝ)*Fintype.card Y ≤ scores f s b (Signal.yes g) := by
  rw [credit]
  have ht : (s:ℝ)*changes f g ≤ b*((Fintype.card X:ℝ)*Fintype.card Y) := by exact_mod_cast h
  linarith

end LogRank.Spectrum
