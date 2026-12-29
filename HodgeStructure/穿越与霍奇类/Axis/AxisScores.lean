import AxisSign
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
open Finset
namespace Axis
variable {ι I J : Type} [Fintype ι]

def toll (x : I → Ball ι) (e : Edge I) :=
  weight (x e.src) (along (x e.dst) e.minus)

theorem tight (x : I → Ball ι) (e : Edge I) : toll x e = 0 ↔ hits x e := by
  unfold toll hits
  rw [equality]
  cases e.minus
  · rfl
  · simp only [along,ite_true]
    refine and_congr_right' ⟨fun h => ?_,fun h => ?_⟩
    · rw [← h,flip_flip]
    · rw [h,flip_flip]

def row (E : Finset (Edge I)) (r : (I → Ball ι) → ℝ) (x : I → Ball ι) :=
  r x * ∏ e ∈ E, toll x e

def triggered (E : Finset (Edge I)) (x : I → Ball ι) := ∃ e ∈ E, hits x e

def accept (E : Finset (Edge I)) (y : I → Bool) := ∃ e ∈ E, bitHit y e

theorem rowNonneg {r : (I → Ball ι) → ℝ} (h : ∀ x, 0 < r x)
    (E : Finset (Edge I)) (x : I → Ball ι) : 0 ≤ row E r x :=
  mul_nonneg (h x).le (prod_nonneg fun _ _ => nonneg _ _)

theorem rowZero {r : (I → Ball ι) → ℝ} (h : ∀ x, 0 < r x)
    (E : Finset (Edge I)) (x : I → Ball ι) : row E r x = 0 ↔ triggered E x := by
  simp only [row,mul_eq_zero,(h x).ne',false_or,prod_eq_zero_iff,tight,triggered]

theorem rowRound (E : Finset (Edge I)) {x : I → Ball ι} (h : triggered E x) :
    accept E (sign ∘ x) := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,round h⟩

theorem rowRay (E : Finset (Edge I)) {v : Ball ι} (h : Active v) (y : I → Bool) :
    triggered E (along v ∘ y) ↔ accept E y := by
  simp only [triggered,ray h,accept]

variable [Fintype J] (E : J → Finset (Edge I)) (R : J → (I → Ball ι) → ℝ)

def score (x : I → Ball ι) := ∑ j, row (E j) (R j) x

theorem scoreZero (h : ∀ j x, 0 < R j x) (x : I → Ball ι) :
    score E R x = 0 ↔ ∀ j, triggered (E j) x := by
  unfold score
  rw [sum_eq_zero_iff_of_nonneg (fun j _ => rowNonneg (h j) _ _)]
  simp only [mem_univ,forall_true_left,rowZero (h _)]

theorem testAll (h : ∀ j x, 0 < R j x) {v : Ball ι} (hv : Active v) :
    (∃ x, score E R x = 0) ↔ ∃ y : I → Bool, score E R (along v ∘ y) = 0 := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨sign ∘ x,(scoreZero E R h _).mpr (fun j => ?_)⟩
    exact (rowRay _ hv _).mpr (rowRound _ ((scoreZero E R h _).mp hx j))
  · rintro ⟨y,hy⟩
    exact ⟨_,hy⟩

end Axis
