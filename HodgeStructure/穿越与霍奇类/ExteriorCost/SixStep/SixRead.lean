import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

namespace SixStep

variable {V R : Type*} [AddCommGroup V] [AddCommGroup R]
def walk (A : V →+ V) : ℕ → V → V
  | 0,x => x
  | k+1,x => A (walk A k x)

structure Read (A : V →+ V) (R : Type*) [AddCommGroup R] (last : ℕ) where
  row : ℕ → V →+ R
  at_zero : ∀ x, row 0 (A x) = 0
  step : ∀ j, j<last → ∀ x, row (j+1) (A x) = row j x

variable {A T W : V →+ V} {last : ℕ}

theorem advance (r : Read A R last) (j k : ℕ) (h : j+k≤last) (x : V) :
    r.row (j+k) (walk A k x) = r.row j x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk,Nat.add_succ,r.step _ (by omega),ih (by omega)]

theorem above (r : Read A R last) (j k : ℕ) (h : j<k) (hv : j≤last) (x : V) :
    r.row j (walk A k x) = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [walk]
    cases j with
    | zero => exact r.at_zero _
    | succ j => rw [r.step _ (by omega),ih j (by omega) (by omega)]

theorem travels (hw : ∀ x,W (A x) = A (W x)) (k : ℕ) (x : V) :
    W (walk A k x) = walk A k (W x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [walk,hw,walk,ih]

theorem commute_shift (hw : ∀ x,W (A x) = A (W x))
    (ht : ∀ x,T (A x) = A (T x)+A (W x)) (k : ℕ) (x : V) :
    T (walk A k x) = walk A k (T x) + k • walk A k (W x) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk,ht,ih,map_add,map_nsmul,travels hw,walk,walk,succ_nsmul,add_assoc]

theorem preserves (hw : ∀ x,W (A x) = A (W x))
    (ht : ∀ x,T (A x) = A (T x)+A (W x)) {k : ℕ} {y : V}
    (h : walk A k y=0) :
    walk A k (W y)=0 ∧ walk A k (T y)=0 := by
  have u : walk A k (W y)=0 := by rw [←travels hw,h,map_zero]
  have e := commute_shift hw ht k y
  simp [u,h] at e
  exact ⟨u,e.symm⟩

end SixStep
