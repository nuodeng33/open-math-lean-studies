module

public import TensorFrontiers.TR19.Hopf.Many.Statement
public import TensorFrontiers.TR19.Hopf.FiveTest.Coefficient
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.Matrix

/-!
# Paired trilinear zeros with a common first argument

Take the second argument of the first evaluation in a fixed two-dimensional
coordinate plane. The two equations use the same first vector. One further
scalar equation enforces orthogonality of their second vectors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19.Hopf

open scoped Matrix

namespace FiveTest

variable {c : ℕ}

private def plane (y : Point 2) : Point 3 := Fin.cons 0 y

private theorem plane_ne {y : Point 2} (h : y ≠ 0) : plane y ≠ 0 := by
  intro he
  apply h
  funext i
  exact congrFun he i.succ

private theorem plane_neg (y : Point 2) : plane (-y) = -plane y := by
  funext i
  cases i using Fin.cases <;> simp [plane]

private theorem plane_cont : Continuous plane := by
  apply continuous_pi
  intro i
  cases i using Fin.cases
  · exact continuous_const
  exact continuous_apply _

variable (f : Point 3 → Point 3 → Point c → Point (c+1))

private def output (w : Many.Inputs (shape c)) : Point (size c) :=
  Fin.snoc (Fin.append (f (w 0) (plane (w 1)) (w 2)) (f (w 0) (w 3) (w 4)))
    (plane (w 1) ⬝ᵥ w 3)

private theorem continuous_output
    (hf : Continuous (fun w : Point 3 × Point 3 × Point c => f w.1 w.2.1 w.2.2)) :
    Continuous (output f) := by
  have hp (i : Fin 5) : Continuous (fun w : Many.Inputs (shape c) => w i) := continuous_apply _
  apply continuous_pi
  intro t
  cases t using Fin.lastCases with
  | last =>
    simp only [output, Fin.snoc_last]
    exact (plane_cont.comp (hp 1)).dotProduct (hp 3)
  | cast t =>
    cases t using Fin.addCases with
    | left j =>
      simp only [output, Fin.snoc_castSucc, Fin.append_left]
      exact (continuous_apply j).comp
        (hf.comp ((hp 0).prodMk ((plane_cont.comp (hp 1)).prodMk (hp 2))))
    | right j =>
      simp only [output, Fin.snoc_castSucc, Fin.append_right]
      exact (continuous_apply j).comp (hf.comp ((hp 0).prodMk ((hp 3).prodMk (hp 4))))

private theorem flip_output
    (hx : ∀ x y z, f (-x) y z = - f x y z)
    (hy : ∀ x y z, f x (-y) z = - f x y z)
    (hz : ∀ x y z, f x y (-z) = - f x y z)
    (i : Fin 5) (w : Many.Inputs (shape c)) (t : Fin (size c)) :
    output f (Many.flip i w) t = if rule c t i then -output f w t else output f w t := by
  cases t using Fin.lastCases with
  | last =>
    simp only [output, rule, Fin.snoc_last]
    fin_cases i <;> simp [Many.flip, orth]
    · have h (y : Point 2) (u : Point 3) : plane (-y) ⬝ᵥ u = -(plane y ⬝ᵥ u) := by
        rw [plane_neg, neg_dotProduct]
      exact h (w 1) (w 3)
    · have h (y u : Point 3) : y ⬝ᵥ -u = -(y ⬝ᵥ u) := by rw [dotProduct_neg]
      exact h (plane (w 1)) (w 3)
  | cast t =>
    cases t using Fin.addCases with
    | left j =>
      simp only [output, rule, Fin.snoc_castSucc, Fin.append_left]
      fin_cases i <;> simp [Many.flip, first]
      · exact congrFun (hx (w 0) (plane (w 1)) (w 2)) j
      · have h (x : Point 3) (y : Point 2) (z : Point c) :
            f x (plane (-y)) z = -f x (plane y) z := by rw [plane_neg, hy]
        exact congrFun (h (w 0) (w 1) (w 2)) j
      · exact congrFun (hz (w 0) (plane (w 1)) (w 2)) j
    | right j =>
      simp only [output, rule, Fin.snoc_castSucc, Fin.append_right]
      fin_cases i <;> simp [Many.flip, second]
      · exact congrFun (hx (w 0) (w 3) (w 4)) j
      · exact congrFun (hy (w 0) (w 3) (w 4)) j
      · exact congrFun (hz (w 0) (w 3) (w 4)) j

end FiveTest

open FiveTest

theorem five_zero_of_many (ht : Many.ZeroProperty 5) {c : ℕ} (hc : c = 5 ∨ c = 6)
    (f : Point 3 → Point 3 → Point c → Point (c+1))
    (hf : Continuous (fun w : Point 3 × Point 3 × Point c => f w.1 w.2.1 w.2.2))
    (hx : ∀ x y z, f (-x) y z = - f x y z)
    (hy : ∀ x y z, f x (-y) z = - f x y z)
    (hz : ∀ x y z, f x y (-z) = - f x y z) :
    ∃ (x y : Point 3) (z : Point c) (u : Point 3) (v : Point c),
      x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧
      y ⬝ᵥ u = 0 ∧ f x y z = 0 ∧ f x u v = 0 := by
  obtain ⟨w, hw, he⟩ := ht (n := shape c) (positive hc) (rule c) (FiveTest.total hc)
    (coefficient hc) (output f) (continuous_output f hf) (flip_output f hx hy hz)
  refine ⟨w 0, plane (w 1), w 2, w 3, w 4,
    hw 0, plane_ne (hw 1), hw 2, hw 3, hw 4, ?_, ?_, ?_⟩
  · simpa only [output, Fin.snoc_last, Pi.zero_apply] using
      congrFun he (Fin.last ((c+1) + (c+1)))
  · funext j
    simpa only [output, Fin.snoc_castSucc, Fin.append_left, Pi.zero_apply] using
      congrFun he (Fin.castAdd (c+1) j).castSucc
  · funext j
    simpa only [output, Fin.snoc_castSucc, Fin.append_right, Pi.zero_apply] using
      congrFun he (Fin.natAdd (c+1) j).castSucc

end TensorFrontiers.TR19.Hopf
