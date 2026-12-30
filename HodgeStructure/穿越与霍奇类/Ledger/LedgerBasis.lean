import LedgerPlaces

namespace ParallelTrace
open Finset
noncomputable section

variable {C I : Type*} [Fintype C] [Fintype I]
def lengthOf (v : I → ℤ) := ∑ i, |v i|
def charge (d v : I → ℤ) := ∑ i, d i * v i
def sector [DecidableEq C] (f : I → C) (d v : I → ℤ) (x : C) :=
  ∑ i, if f i = x then d i * v i else 0

def cross [DecidableEq C] (f : I → C) (d : I → ℤ) (s : Set C) (L : ℤ) : Prop :=
  ∃ t : I → ℤ, (∀ i, f i ∉ s → t i = 0) ∧ lengthOf t ≤ L ∧
    charge d t = 0 ∧ ∃ x, sector f d t x ≠ 0

def productData (f : I → C) (H : ℤ) (d : I → ℤ) (p : C × I) : ℤ :=
  H^(place f p) * d p.2

def takeDiag (f : I → C) (t : C × I → ℤ) (i : I) := t (f i,i)

def feed (d : I → ℤ) (t : C × I → ℤ) (p : C × I) := d p.2 * t p

theorem massBound {B : ℤ} {d : I → ℤ} (hb : ∀ i, |d i| ≤ B)
    (t : C × I → ℤ) : (∑ p, |feed d t p|) ≤ B * lengthOf t := by
  unfold lengthOf feed
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

theorem diagCost (f : I → C) (t : C × I → ℤ) :
    lengthOf (takeDiag f t) ≤ lengthOf t := by
  unfold lengthOf
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_le_sum
  intro i _
  exact single_le_sum (f:= fun x => |t (x,i)|) (fun x _ => abs_nonneg _) (mem_univ (f i))

theorem allTests {f : I → C} {H B K : ℤ} {d : I → ℤ} {t : C × I → ℤ}
    (hb : ∀ i, |d i| ≤ B) (hp : 0 ≤ B) (hh : B*K < H)
    (hl : lengthOf t ≤ K) (hz : charge (productData f H d) t = 0) :
    ∀ n, coefficient (place f) (feed d t) n = 0 := by
  apply readAll H
  · exact ((massBound hb t).trans (mul_le_mul_of_nonneg_left hl hp)).trans_lt hh
  · simpa only [charge,productData,feed,mul_assoc] using hz

theorem diagonal {f : I → C} {d : I → ℤ} {t : C × I → ℤ}
    (h : ∀ n, coefficient (place f) (feed d t) n = 0) :
    charge d (takeDiag f t) = 0 := by
  have he := h (topSpot C)
  rw [onTrace] at he
  exact he

end
end ParallelTrace
