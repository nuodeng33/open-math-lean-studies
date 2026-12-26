module

public import TensorFrontiers.TR19.Small.DoubleGeneral.Coefficient
public import Mathlib.Data.Matrix.Mul

/-!
# Two orthogonal kernel vectors in dimensions congruent to two modulo four

Restrict the first kernel vector to a coordinate hyperplane. The constraint
on its inner product with the second kernel vector precedes the two blocks
of equations, matching the order of the mixed character calculation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19.Hopf

open Borsuk
open scoped Matrix

namespace DoubleGeneral

variable {m : ℕ}

private def extend (y : Point m) : Point (m+1) := Fin.cons 0 y

private theorem extend_neg (y : Point m) : extend (-y) = -extend y := by
  funext i
  cases i using Fin.cases <;> simp [extend]

private theorem extend_ne {y : Point m} (hy : y ≠ 0) : extend y ≠ 0 := by
  intro he
  apply hy
  funext i
  exact congrFun he i.succ

private theorem extend_cont : Continuous (extend (m := m)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases
  · exact continuous_const
  exact continuous_apply _

variable (f : Point 5 → Point (m+1) → Point (m+1))

private def output (x : Point 5) (y : Point m) (z : Point (m+1)) :
    Point ((m+1) + (m+1) + 1) :=
  Fin.cons (extend y ⬝ᵥ z) (Fin.append (f x (extend y)) (f x z))

private theorem output_cont (hc : Continuous (Function.uncurry f)) :
    Continuous (fun u : Domain 5 m (m+1) => output f u.1 u.2.1 u.2.2) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [output, Fin.cons_zero, dotProduct]
    apply continuous_finsetSum
    intro j _
    exact ((continuous_apply j).comp (extend_cont.comp continuous_snd.fst)).mul
      ((continuous_apply j).comp continuous_snd.snd)
  | succ i =>
    cases i using Fin.addCases with
    | left j =>
      simp only [output, Fin.cons_succ, Fin.append_left]
      exact (continuous_apply j).comp (hc.comp
        (continuous_fst.prodMk (extend_cont.comp continuous_snd.fst)))
    | right j =>
      simp only [output, Fin.cons_succ, Fin.append_right]
      exact (continuous_apply j).comp (hc.comp (continuous_fst.prodMk continuous_snd.snd))

private theorem obtain_pair (hb : (m+1) % 4 = 2)
    (hc : Continuous (Function.uncurry f))
    (hx : ∀ x y, f (-x) y = -f x y) (hy : ∀ x y, f x (-y) = -f x y) :
    ∃ x y z, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ y ⬝ᵥ z = 0 ∧ f x y = 0 ∧ f x z = 0 := by
  have hu : ∀ x y z i, output f (-x) y z i =
      if (rule (m+1) i).1 then -output f x y z i else output f x y z i := by
    intro x y z i
    cases i using Fin.cases with
    | zero => simp [output, rule, yz]
    | succ i =>
      cases i using Fin.addCases <;>
        simp only [output, rule, Fin.cons_succ, Fin.append_left, Fin.append_right] <;>
        simp [pairChar, xz, hx]
  have hv : ∀ x y z i, output f x (-y) z i =
      if (rule (m+1) i).2.1 then -output f x y z i else output f x y z i := by
    intro x y z i
    cases i using Fin.cases with
    | zero => simp [output, rule, yz, extend_neg]
    | succ i =>
      cases i using Fin.addCases <;>
        simp only [output, rule, Fin.cons_succ, Fin.append_left, Fin.append_right] <;>
        simp [pairChar, xz, extend_neg, hy]
  have hw : ∀ x y z i, output f x y (-z) i =
      if (rule (m+1) i).2.2 then -output f x y z i else output f x y z i := by
    intro x y z i
    cases i using Fin.cases with
    | zero => simp [output, rule, yz]
    | succ i =>
      cases i using Fin.addCases <;>
        simp only [output, rule, Fin.cons_succ, Fin.append_left, Fin.append_right] <;>
        simp [pairChar, xz, hy]
  obtain ⟨x, y, z, hx', hy', hz', he⟩ := mixed_zero (by decide : 0 < 5)
    (by omega : 0 < m) (by omega : 0 < m+1) (rule (m+1)) (by omega) (coefficient hb)
    (output f) (output_cont f hc) hu hv hw
  refine ⟨x, extend y, z, hx', extend_ne hy', hz', ?_, ?_, ?_⟩
  · simpa [output] using congrFun he 0
  · funext i
    simpa [output] using congrFun he (Fin.castAdd (m+1) i).succ
  · funext i
    simpa only [output, Fin.cons_succ, Fin.append_right, Pi.zero_apply] using
      congrFun he (Fin.natAdd (m+1) i).succ

end DoubleGeneral

/-- Simultaneous annihilation of two orthogonal nonzero inputs. -/
theorem double_zero_general {b : ℕ} (hb : b % 4 = 2)
    (f : Point 5 → Point b → Point b) (hc : Continuous (Function.uncurry f))
    (hx : ∀ x y, f (-x) y = -f x y) (hy : ∀ x y, f x (-y) = -f x y) :
    ∃ x y z, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ y ⬝ᵥ z = 0 ∧ f x y = 0 ∧ f x z = 0 := by
  cases b with
  | zero => omega
  | succ m => exact DoubleGeneral.obtain_pair f hb hc hx hy

end TensorFrontiers.TR19.Hopf
