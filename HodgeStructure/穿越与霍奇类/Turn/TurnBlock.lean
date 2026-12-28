import TurnSeries
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

open PowerSeries

namespace Block

/-- The original matrix over a commutative ring. In the expansion below
the long variable t is set equal to u*s. -/
def raw {R : Type*} [CommRing R] (m : ℕ) (U T A Z : R) : Matrix (Fin 2) (Fin 2) R :=
  !![U-A*T, 1; Z*T^(m+1), A*T]

def matrix (m : ℕ) (a x : ℂ) : Matrix (Fin 2) (Fin 2) Series :=
  raw m u (u*X) (lift (a/2)) (lift x)

def eqn (m : ℕ) (a x : ℂ) (y : Series) : Series :=
  (y • (1 : Matrix (Fin 2) (Fin 2) Series) - matrix m a x).det

theorem center {R : Type*} [CommRing R] (m : ℕ) (U A Z : R) :
    raw m U 0 A Z ^ 2 = U • raw m U 0 A Z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two,raw]

theorem equation (m : ℕ) (a x : ℂ) (y : Series) :
    eqn m a x y = (y-u+lift (a/2)*(u*X))*(y-lift (a/2)*(u*X)) -
      lift x*(u*X)^(m+1) := by
  simp [eqn,matrix,raw,Matrix.det_fin_two]
  left
  ring

/-- The spectral root selected by y(0)=u, as an actual integral
series after the substitution t=u*s. -/
def root (m : ℕ) (a x : ℂ) : Series :=
    u - lift (a/2)*(u*X) + C (U^m) * (X^(m+1) * V m a x)

theorem centered (m : ℕ) (a x : ℂ) : constantCoeff (root m a x) = U := by
  simp [root,u]

theorem root_eq (m : ℕ) (a x : ℂ) (hm : 1 ≤ m) : eqn m a x (root m a x) = 0 := by
  rw [equation]
  have ha : lift (a/2) + lift (a/2) = lift a := by
    unfold lift const
    rw [← map_add,← map_add,add_halves]
  have hu : u^(m+1)*u^(m-1) = u^m*u^m := by
    rw [← pow_add,← pow_add,show m+1+(m-1)=m+m by omega]
  have e := congrArg (fun v => v*((u*X)^(m+1))) (expansion m a x)
  rw [show C (U^(m-1))=u^(m-1) from map_pow _ _ _,← ha] at e
  unfold root
  rw [show C (U^m) = u^m from map_pow _ _ _]
  linear_combination e - (X^(m+1))^2 * (V m a x)^2 * hu

theorem unique (m : ℕ) (a x : ℂ) (hm : 1 ≤ m) {y : Series}
    (hc : constantCoeff y = U) (he : eqn m a x y = 0) :
    y = root m a x := by
  have hu := root_eq m a x hm
  rw [equation] at he hu
  have h : (y - root m a x) * (y + root m a x - u) = 0 := by
    linear_combination he - hu
  have hn : y + root m a x - u ≠ 0 := by
    intro hz
    have t := congrArg constantCoeff hz
    simp [centered,hc,u,U] at t
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hn)

end Block

end SpectralMenu
end
