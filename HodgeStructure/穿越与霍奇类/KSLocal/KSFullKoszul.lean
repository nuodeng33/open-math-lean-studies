import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

namespace KSKoszul
open scoped BigOperators

/-- Coordinates of the codimension-two Koszul complex shifted by -1.
Indices 0, (1,2), 3 have cohomological degrees -1, 0, 1. -/
abbrev Box (M : Type*) := Fin 4 → M

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def bottom (m : M) : Box M := ![0,0,0,m]

def D (f : R × R) (x : Box M) : Box M :=
  ![0,f.2 • x 0, -(f.1 • x 0), -(f.1 • x 1) - f.2 • x 2]

theorem differential (f : R × R) (x : Box M) : D f (D f x) = 0 := by
  funext i
  fin_cases i <;> simp [D]
  rw [smul_comm,neg_add_cancel]

theorem restrictClosed (f : R × R) (x : M) : D f (bottom x) = 0 := by
  funext i
  fin_cases i <;> simp [D,bottom]

theorem gysinClosed (f : R × R) (x : Box M) : D f x 0 = 0 := rfl

theorem plusD (f : R × R) (x y : Box M) : D f (x+y) = D f x + D f y := by
  funext i
  fin_cases i <;> simp [D,smul_add]
  <;> abel

theorem minusD (f : R × R) (x y : Box M) : D f (x-y) = D f x - D f y := by
  funext i
  fin_cases i <;> simp [D,smul_sub]
  <;> abel

theorem scaleD (f : R × R) (s : R) (x : Box M) : D f (s • x) = s • D f x := by
  funext i
  fin_cases i <;> simp [D,smul_sub,smul_comm s]

/-- f₁ is injective and f₂ is injective modulo f₁. -/
structure Regular (f : R × R) (M : Type*) [AddCommGroup M] [Module R M] : Prop where
  first : ∀ x : M, f.1 • x = 0 → x = 0
  next : ∀ x y : M, f.2 • x = f.1 • y → ∃ z, x = f.1 • z

theorem syzygy {f : R × R} (h : Regular f M) (x y : M) (he : f.1 • x + f.2 • y = 0) :
    ∃ z, x = f.2 • z ∧ y = -(f.1 • z) := by
  have a : f.2 • y = f.1 • (-x) := by rw [smul_neg]; exact eq_neg_of_add_eq_zero_right he
  obtain ⟨t,ht⟩ := h.next _ _ a
  rw [ht,smul_comm f.2 f.1,←smul_add] at he
  have b := h.first _ he
  exact ⟨-t,by rw [smul_neg]; exact eq_neg_of_add_eq_zero_left b,
       by rw [smul_neg,neg_neg,ht]⟩

theorem normal {f : R × R} (h : Regular f M) (x : Box M) (hx : D f x = 0) :
    ∃ u, x = D f u + bottom (x 3) := by
  have a : -(f.1 • x 0) = 0 := congrFun hx 2
  have b : -(f.1 • x 1) - f.2 • x 2 = 0 := congrFun hx 3
  rw [neg_eq_zero] at a
  rw [←neg_add',neg_eq_zero] at b
  obtain ⟨z,h1,h2⟩ := syzygy h _ _ b
  refine ⟨![z,0,0,0],?_⟩
  funext i
  fin_cases i <;> simp [D,bottom,h.first _ a,h1,h2]

def ideal (f : R × R) (x : M) := ∃ a b : M, x = f.1 • a + f.2 • b

theorem quotient (f : R × R) (x : M) : (∃ u, D f u = bottom x) ↔ ideal f x := by
  constructor
  · rintro ⟨u,h⟩
    have q : -(f.1 • u 1)-f.2 • u 2 = x := congrFun h 3
    exact ⟨-u 1,-u 2,by rw [←q,smul_neg,smul_neg,sub_eq_add_neg]⟩
  · rintro ⟨a,b,rfl⟩
    refine ⟨![0,-a,-b,0],?_⟩
    funext i
    fin_cases i <;> simp [D,bottom]

end KSKoszul
