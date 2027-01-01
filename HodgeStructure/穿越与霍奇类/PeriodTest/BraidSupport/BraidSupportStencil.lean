import BraidSupportTable

/-! The stencil transported back through the crossed loops. -/

namespace BraidSupport

variable {I J K L : Type*} [Fintype K] [Fintype L]

def left (A : Matrix I K ℚ) (a : I → K → ℚ) (i k : I) := ∑ z, A i z * a k z

def right (B : Matrix L J ℚ) (b : J → L → ℚ) (j l : J) := ∑ z, b l z * B z j

variable [LinearOrder I] [LinearOrder J]

def start (c : I → I → ℚ) (i k : I) := if i = k then 1 else if k < i then c i k else 0

def stop (c : J → J → ℚ) (j l : J) := if j = l then 1 else if j < l then c j l else 0

def dx (A : Matrix I K ℚ) (a : I → K → ℚ) (b : J → L → ℚ)
    (u : I × J) : Matrix I L ℚ :=
  Matrix.of fun i z => start (left A a) i u.1 * b u.2 z

def dy (B : Matrix L J ℚ) (a : I → K → ℚ) (b : J → L → ℚ)
    (u : I × J) : Matrix K J ℚ :=
  Matrix.of fun z j => a u.1 z * stop (right B b) j u.2

def coeff (A : Matrix I K ℚ) (B : Matrix L J ℚ) (a : I → K → ℚ) (b : J → L → ℚ)
    (u v : I × J) : ℚ :=
  table A B (dx A a b v) (dy B a b v) u.1 u.2

theorem mixed (A : Matrix I K ℚ) (B : Matrix L J ℚ) (a : I → K → ℚ) (b : J → L → ℚ)
    (i k : I) (j l : J) :
    coeff A B a b (i,j) (k,l) =
      start (left A a) i k * right B b j l - left A a i k * stop (right B b) j l := by
  simp only [coeff, table, Matrix.sub_apply, Matrix.mul_apply, dx, dy, Matrix.of_apply]
  rw [right, left, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_assoc]

variable {A : Matrix I K ℚ} {B : Matrix L J ℚ}
  {a : I → K → ℚ} {b : J → L → ℚ}

theorem same_row (ha : ∀ i, left A a i i = 2) (i : I) {j l : J} (h : j ≠ l) :
    coeff A B a b (i,j) (i,l) = if j < l then -right B b j l else right B b j l := by
  rw [mixed, start, stop, ite_eq_left rfl, ite_eq_right h, ha]
  split <;> ring

theorem same_col (hb : ∀ j, right B b j j = 2) (j : J) {i k : I} (h : i ≠ k) :
    coeff A B a b (i,j) (k,j) = if k < i then left A a i k else -left A a i k := by
  rw [mixed, start, stop, ite_eq_right h, ite_eq_left rfl, hb]
  split <;> ring

theorem self_zero (ha : ∀ i, left A a i i = 2) (hb : ∀ j, right B b j j = 2)
    (u : I × J) : coeff A B a b u u = 0 := by
  obtain ⟨i,j⟩ := u
  rw [mixed, start, stop, ite_eq_left rfl, ite_eq_left rfl, ha, hb]
  ring

end BraidSupport
