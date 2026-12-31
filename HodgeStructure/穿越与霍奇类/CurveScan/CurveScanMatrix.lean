import CurveScanDigits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Field.Basic

/-! Sparse rows give a full system of scalar tests, with no bound on the
digits of the competing coefficients. All indices are finite in a jet. -/
open Finset
namespace CurveScan
variable {p r : ℕ} {F D C : Type*} [Field F]

def height (p r : ℕ) := ((p-1)*r+1)*p^r

def row (p : ℕ) (s : Finset (List ℕ)) (coef : D → List ℕ → F)
    (tag : D → List ℕ → C) (v : C → F) (d : D) (l : ℕ) :=
  ∑ x ∈ s with degree p x = l, coef d x * v (tag d x)

theorem read (hp : 1 < p) (s : Finset (List ℕ)) (len : ∀ x ∈ s, x.length = r)
    (coef : D → List ℕ → F) (tag : D → List ℕ → C)
    (v : C → F) (d : D) (x : List ℕ) (hx : x ∈ s) (h : valid p x) :
    row p s coef tag v d (degree p x) = coef d x * v (tag d x) := by
  unfold row
  have h0 : s.filter (fun y => degree p y = degree p x) = {x} := by
    ext y
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hy,e⟩
      exact inject hp ((len y hy).trans (len x hx).symm) h e
    · rintro rfl
      exact ⟨hx,rfl⟩
  rw [h0, sum_singleton]

theorem coordinates (hp : 1 < p) (s : Finset (List ℕ))
    (len : ∀ x ∈ s, x.length = r)
    (coef : D → List ℕ → F) (tag : D → List ℕ → C)
    (hit : ∀ c, ∃ d x, x ∈ s ∧ valid p x ∧ tag d x = c ∧ coef d x ≠ 0)
    (v w : C → F)
    (equal : ∀ d l, l < height p r → row p s coef tag v d l = row p s coef tag w d l) :
    v = w := by
  ext c
  obtain ⟨d,x,hx,h,ht,hn⟩ := hit c
  have hdeg : degree p x < height p r := by
    simpa only [height, len x hx] using degree_le h
  have e := equal d (degree p x) hdeg
  rw [read hp s len coef tag v d x hx h, read hp s len coef tag w d x hx h,
    ht] at e
  exact mul_left_cancel₀ hn e

theorem no_hidden (hp : 1 < p) (s : Finset (List ℕ))
    (len : ∀ x ∈ s, x.length = r)
    (coef : D → List ℕ → F) (tag : D → List ℕ → C)
    (hit : ∀ c, ∃ d x, x ∈ s ∧ valid p x ∧ tag d x = c ∧ coef d x ≠ 0)
    (v : C → F) (zero : ∀ d l, l < height p r → row p s coef tag v d l = 0) :
    v = 0 := by
  apply coordinates hp s len coef tag hit
  intro d l hl
  rw [zero d l hl]
  simp [row]

end CurveScan
