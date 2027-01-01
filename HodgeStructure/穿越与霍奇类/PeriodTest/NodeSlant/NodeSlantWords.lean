import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas

namespace NodeSlant
noncomputable section
open Function

abbrev Letter (g : ℕ) := Bool × Fin g
abbrev Word (g r : ℕ) := Fin r → Letter g
abbrev Tensor (g r : ℕ) := Word g r → ℚ

variable {g r : ℕ}

def e (i : Fin g) : Letter g := (false, i)
def f (i : Fin g) : Letter g := (true, i)

def setTwo (w : Word g r) (a b : Fin r) (i j : Letter g) : Word g r :=
  update (update w a i) b j

def Harmonic (x : Tensor g r) : Prop :=
  ∀ (a b : Fin r), a ≠ b → ∀ w,
    (∑ i, x (setTwo w a b (f i) (e i))) = ∑ i, x (setTwo w a b (e i) (f i))

def row (x : Tensor g r) (a : Fin r) (i j : Fin g) (w : Word g r) : ℚ :=
  if w a = e i then x (update w a (f j)) else 0

def raiseOne (x : Tensor g r) (i j : Fin g) (w : Word g r) : ℚ :=
  ∑ a, row x a i j w

def raiseSym (x : Tensor g r) (i j : Fin g) (w : Word g r) : ℚ :=
  raiseOne x i j w + raiseOne x j i w

def flipAt (a : Fin r) : (Word g r × Letter g) ≃ (Word g r × Letter g) where
  toFun v := (update v.1 a v.2, v.1 a)
  invFun v := (update v.1 a v.2, v.1 a)
  left_inv v := by simp
  right_inv v := by simp

theorem sum_at (a : Fin r) (F : Word g r → ℚ) :
    ∑ w, ∑ u, F (update w a u) = (Fintype.card (Letter g) : ℚ) * ∑ w, F w := by
  have h := Equiv.sum_comp (flipAt (g := g) a) (fun v => F v.1)
  simp only [Fintype.sum_prod_type (α₁ := Word g r), flipAt, Equiv.coe_fn_mk] at h
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum] using h

theorem sum_two (a b : Fin r) (F : Word g r → ℚ) :
    ∑ w, ∑ i, ∑ j, F (setTwo w a b i j) =
      (Fintype.card (Letter g) : ℚ) * ((Fintype.card (Letter g) : ℚ) * ∑ w, F w) := by
  have h := sum_at a (fun w => ∑ j, F (update w b j))
  rw [sum_at b F] at h
  exact h

end
end NodeSlant
