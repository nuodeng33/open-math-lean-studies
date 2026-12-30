import KSFullNormals
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

namespace KSClifford.System
open Finset
noncomputable section
variable {I N : Type*} [Fintype N] [DecidableEq N] [Fintype I]
variable (F : System ℝ I N)

/-- A positive ordered orthogonal frame, allowing nonunit rays. -/
def orthogonalTriple (a b c : I → ℝ) :=
   F.dot a b = 0 ∧ F.dot a c = 0 ∧ F.dot b c = 0 ∧
   0 < F.dot a a ∧ 0 < F.dot b b ∧ 0 < F.dot c c

def bundleRows (a b c : I → ℝ) : Matrix (Fin 3) I ℝ := Matrix.of ![a,b,c]

def sameOrientation (a b c x y z : I → ℝ) :=
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, 0 < M.det ∧
      bundleRows x y z = M * bundleRows a b c

def tilt (a x : I → ℝ) := x - (F.dot a x) • a

theorem moveIncoming (a q x : I → ℝ) (h : 0 < 1-F.dot a x^2) :
    sameOrientation q a (F.normalRay a q x) a (F.tilt a x) (F.swappedRay a q x) := by
  let s := F.dot q x
  let r := F.dot a x
  refine ⟨!![0,1,0; s,0,1; 1-r^2-s^2,0,-s],?_,?_⟩
  · rw [Matrix.det_fin_three]
    simp
    change 0 < 1 - r^2 at h
    linarith
  · ext i j
    fin_cases i <;> simp [bundleRows,Matrix.mul_apply,Fin.sum_univ_three,normalRay,swappedRay,tilt,s,r]
    ring

theorem moveOutgoing (a x y : I → ℝ) (h : 0 < 1-F.dot a x^2) :
    sameOrientation x y (F.normalRay x y a) a (F.tilt a x) (F.swappedRay x y a) := by
  let s := F.dot y a
  let r := F.dot x a
  refine ⟨!![r,s,1; 1-r^2,-r*s,-r; 0,1-r^2-s^2,-s],?_,?_⟩
  · rw [Matrix.det_fin_three]
    simp
    rw [F.dot_swap] at h
    convert h using 1
    dsimp [r]
    ring
  · ext i j
    fin_cases i <;> simp [bundleRows,Matrix.mul_apply,Fin.sum_univ_three,normalRay,swappedRay,tilt,s,r,F.dot_swap a x] <;> ring

theorem rawFrame {x y z : I → ℝ} (h : F.orthonormal x y) (hz : F.positiveNormal x y z) :
    F.orthogonalTriple x y z := by
  exact ⟨h.2.2,hz.1,hz.2.1,by rw [h.1]; norm_num,by rw [h.2.1]; norm_num,hz.2.2⟩

theorem tiltFrame {a x z : I → ℝ} (ha : F.dot a a = 1) (hx : F.dot x x = 1)
    (h : 0 < 1-F.dot a x^2) (hz : F.positiveNormal a x z) :
    F.orthogonalTriple a (F.tilt a x) z := by
  have e : F.dot (F.tilt a x) (F.tilt a x) = 1 - F.dot a x^2 := by
    simp only [tilt,dot_s,dotLeft,dotScale,dot_m,ha,hx]
    rw [F.dot_swap x a]
    ring
  refine ⟨?_,hz.1,?_,by rw [ha]; norm_num,e.symm ▸ h,hz.2.2⟩
  · rw [tilt,dot_s,dot_m,ha,mul_one,sub_self]
  · rw [tilt,dotLeft,dotScale,hz.1,hz.2.1,mul_zero,sub_zero]

end
end KSClifford.System
