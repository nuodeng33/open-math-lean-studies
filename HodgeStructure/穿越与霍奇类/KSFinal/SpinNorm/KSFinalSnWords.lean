import KSFinalSnCarrier
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Group.Abs

namespace KSFinal
namespace SpinNorm

abbrev Slot := Fin 4
abbrev Bag := Slot → ℤ
abbrev Mask := Slot → Prop

def total (x : Bag) : ℤ := ∑ i, x i
def mass (x : Bag) : ℤ := ∑ i, |x i|
def width (x y : Bag) : ℤ := max (mass x) (mass y)

def Supported (S : Mask) (x : Bag) : Prop := ∀ i, x i ≠ 0 → S i
def Rich (S : Mask) : Prop := ∀ i, ∃ j, j ≠ i ∧ S j

def Tied (d : ℤ) (x y : Bag) : Prop :=
  (∀ i, x i = y i - d) ∧ total y = 2 * d

def Tile (x y : Bag) : Prop :=
  mass x = 2 ∧ mass y = 2 ∧ ∃ d, Tied d x y

def Fits (a x : Bag) : Prop := ∀ i, |x i| = |a i| + |x i - a i|

theorem total_of_tied {d : ℤ} {x y : Bag} (h : Tied d x y) :
    total x = -2*d := by
  calc
    total x = total y - ∑ _ : Slot, d := by
      unfold total
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => h.1 i
    _ = -2*d := by rw [h.2]; simp [Slot]; ring

@[simp] theorem total_neg (x : Bag) : total (-x) = -total x := by
  simp [total, Finset.sum_neg_distrib]

@[simp] theorem total_sub (x y : Bag) : total (x - y) = total x - total y := by
  simp [total, Finset.sum_sub_distrib]

theorem Tied.neg {d : ℤ} {x y : Bag} (h : Tied d x y) :
    Tied (-d) (-x) (-y) := by
  refine ⟨fun i => ?_, by rw [total_neg, h.2]; ring⟩
  rw [Pi.neg_apply, Pi.neg_apply, h.1 i]
  ring

theorem Tied.dual {d : ℤ} {x y : Bag} (h : Tied d x y) :
    Tied d (-y) (-x) := by
  refine ⟨fun i => ?_, by rw [total_neg, total_of_tied h]; ring⟩
  rw [Pi.neg_apply, Pi.neg_apply, h.1 i]
  ring

theorem Tied.sub {d c : ℤ} {x y a b : Bag} (h : Tied d x y) (g : Tied c a b) :
    Tied (d-c) (x-a) (y-b) := by
  refine ⟨fun i => ?_, by rw [total_sub, h.2, g.2]; ring⟩
  rw [Pi.sub_apply, Pi.sub_apply, h.1 i, g.1 i]
  ring

@[simp] theorem mass_neg (x : Bag) : mass (-x) = mass x := by simp [mass]

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]

theorem mass_nn (x : Bag) : 0 ≤ mass x := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem mass_add_le (x y : Bag) : mass (x+y) ≤ mass x + mass y := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i)

theorem Fits.mass_eq {a x : Bag} (h : Fits a x) : mass x = mass a + mass (x-a) := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h i

theorem Fits.support {S : Mask} {a x : Bag} (h : Fits a x) (s : Supported S x) :
    Supported S a ∧ Supported S (x-a) := by
  have e : ∀ i, x i = 0 → a i = 0 := by
    intro i hi
    have hz := h i
    rw [hi, abs_zero] at hz
    exact abs_eq_zero.mp (by linarith [abs_nonneg (a i), abs_nonneg (0-a i)])
  constructor
  · exact fun i hi => s i (fun h0 => hi (e i h0))
  · intro i hi
    exact s i fun h0 => hi (by rw [Pi.sub_apply, h0, e i h0, sub_zero])

theorem supported_neg {S : Mask} {a : Bag} (h : Supported S a) :
    Supported S (-a) := by
  intro i hi
  exact h i fun h0 => hi (by simp [h0])

end SpinNorm
end KSFinal
