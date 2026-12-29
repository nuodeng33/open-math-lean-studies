module

public import LogRank.DualBandCells

/-! The four sign classes of a pair of functionals suffice to witness the common binary words. This follows the four-class test of the Hodge branch, with unequal budgets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DualBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure RealMenu StructureCompetition
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

variable [Fintype X]

def yes (x : ℝ) := decide (0 ≤ x)
def spin (z : X → ℝ) (i : X) : ℝ := if yes (z i) then 1 else -1
def bucket (x y : X → ℝ) (u v : Bool) := univ.filter fun i =>
  yes (x i) = u ∧ yes (y i) = v

def amt (x y z : X → ℝ) (u v : Bool) := ∑ i ∈ bucket x y u v, |z i|

theorem pos (x y z : X → ℝ) (u v : Bool) :
    0 ≤ amt x y z u v := sum_nonneg fun _ _ => abs_nonneg _

theorem split (x y z : X → ℝ) :
    amt x y z true true + amt x y z true false + amt x y z false true +
      amt x y z false false = ∑ i, |z i| := by
  simp only [amt,bucket,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases yes (x i) <;> cases yes (y i) <;> simp

theorem aligned (x y : X → ℝ) :
    amt x y x true true - amt x y x true false - amt x y x false true +
      amt x y x false false = ∑ i, x i * spin y i := by
  simp only [amt,bucket,sum_filter,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : 0 ≤ x i
  · cases hy : yes (y i) <;> simp [spin,hy,show yes (x i) = true by simp [yes,h],abs_of_nonneg h]
  cases hy : yes (y i) <;> simp [spin,hy,show yes (x i) = false by simp [yes,h],abs_of_neg (lt_of_not_ge h)]

def select (a b c d u v : Bool) := if u then (if v then a else b) else (if v then c else d)

def word (x y : X → ℝ) (a b c d : Bool) (i : X) :=
  select a b c d (yes (x i)) (yes (y i))

def val (w : X → Bool) (z : X → ℝ) := ∑ i, z i * (if w i then (1:ℝ) else 0)

def takeIf (v : Bool) (z : ℝ) := if v then z else 0

theorem test (x y : X → ℝ) (a b c d : Bool) :
    val (word x y a b c d) x =
      takeIf a (amt x y x true true) + takeIf b (amt x y x true false) -
      takeIf c (amt x y x false true) - takeIf d (amt x y x false false) := by
  have e (i : Bool) (f : X → ℝ) : takeIf i (∑ x, f x) = ∑ x, takeIf i (f x) := by
    cases i <;> simp [takeIf]
  simp only [val,amt,bucket,sum_filter,e,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hx : 0 ≤ x i
  · have h : yes (x i) = true := by simp [yes,hx]
    cases hy : yes (y i) <;> simp [takeIf,word,select,h,hy,abs_of_nonneg hx]
  have h : yes (x i) = false := by simp [yes,hx]
  cases hy : yes (y i) <;> simp [takeIf,word,select,h,hy,abs_of_neg (lt_of_not_ge hx)] <;> split <;> simp

end LogRank.DualBand
