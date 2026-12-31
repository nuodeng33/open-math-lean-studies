import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OddSource

/-- A signed sum, with its number of entries and total absolute degree.
    A term indexed by k stands for |k| copies with a common sign. -/
inductive Word (S : Set ℤ) : ℤ → ℤ → ℤ → Prop where
  | empty : Word S 0 0 0
  | term {a : ℤ} (ha : a ∈ S) (k : ℤ) : Word S (a * k) |k| (a * |k|)
  | join {u v l k c d : ℤ} : Word S u l c → Word S v k d → Word S (u+v) (l+k) (c+d)

def Covers (S : Set ℤ) (L W : ℤ) : Prop :=
  ∃ l c : ℤ, Word S 1 l c ∧ l ≤ L ∧ c ≤ W

/-- Equivalent to gcd(S) = 1 for a finite nonempty collection of positive integers. -/
def Primitive (S : Set ℤ) : Prop := ∀ m : ℤ, 1 < m → ∃ a ∈ S, ¬ m ∣ a

variable {S : Set ℤ} {u l c L W b : ℤ}

theorem wordBound (hu : Word S u l c) (hb : ∀ a ∈ S, 1 ≤ a ∧ a ≤ b) :
    0 ≤ l ∧ |u| ≤ c ∧ c ≤ b*l := by
  induction hu with
  | empty => simp
  | @term a ha k =>
    obtain ⟨h, g⟩ := hb a ha
    have hx := abs_nonneg k
    refine ⟨hx, ?_, mul_le_mul_of_nonneg_right g hx⟩
    rw [abs_mul, abs_of_nonneg (show 0 ≤ a by omega)]
  | @join x y i j e f _ _ hx hy =>
    obtain ⟨h₁,h₂,h₃⟩ := hx
    obtain ⟨h₄,h₅,h₆⟩ := hy
    exact ⟨by omega, (abs_add_le _ _).trans (add_le_add h₂ h₅), by rw [mul_add]; omega⟩

theorem dividesWord (hu : Word S u l c) (hd : ∀ a ∈ S, b ∣ a) : b ∣ u := by
  induction hu with
  | empty => exact Int.dvd_zero _
  | term ha k => exact Int.dvd_trans (hd _ ha) (Int.dvd_mul_right _ _)
  | join _ _ hx hy => exact Int.dvd_add hx hy

theorem necessary (hu : Word S 1 l c) : Primitive S := by
  intro m hm
  by_contra hd
  have hs : ∀ a ∈ S, m ∣ a := by
    intro a ha
    by_contra he
    exact hd ⟨a,ha,he⟩
  have := Int.eq_one_of_dvd_one (by omega) (dividesWord hu hs)
  omega

theorem coverPair {a x y : ℤ} (ha : a ∈ S) (hb : b ∈ S)
    (he : a*x+b*y=1) (hl : |x|+|y| ≤ L) (hw : a*|x|+b*|y| ≤ W) : Covers S L W := by
  have hu := Word.join (Word.term ha x) (Word.term hb y)
  rw [he] at hu
  exact ⟨_,_,hu,hl,hw⟩

end OddSource
