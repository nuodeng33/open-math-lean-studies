module

public import LogRank.BrookWord
public import LogRank.BrookSplitTruncate

/-! The two pure homomorphisms and the product of independent coefficient arrays. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Moment Jet
open scoped Classical

variable {Z : Type} [Fintype Z] {k : ℕ}

def tensorWord (x y : R₁ Z k) : R₂ Z k :=
  (coeff₂ Z k).symm (tens (coeff₁ Z k x) (coeff₁ Z k y))

@[simp] theorem coeff₂_tensorWord (x y : R₁ Z k) :
    coeff₂ Z k (tensorWord x y) = tens (coeff₁ Z k x) (coeff₁ Z k y) :=
  (coeff₂ Z k).apply_symm_apply _

theorem tensorWord_mul (x y u v : R₁ Z k) :
    tensorWord x y * tensorWord u v = tensorWord (x*u) (y*v) := by
  apply (coeff₂ Z k).injective
  funext ⟨a,b⟩
  rw [coeff₂_mul,coeff₂_tensorWord,coeff₂_tensorWord,coeff₂_tensorWord,coeff₁_mul,coeff₁_mul]
  simp only [mix,tens,mulVec,dotProduct,transpose_apply]
  rw [Finset.sum_mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

@[simp] theorem tensorWord_one (Z : Type) [Fintype Z] (k : ℕ) :
    tensorWord (1 : R₁ Z k) 1 = 1 := by
  apply (coeff₂ Z k).injective
  simp

def pureLeft (Z : Type) [Fintype Z] (k : ℕ) : R₁ Z k →ₐ[ℝ] R₂ Z k where
  toFun x := tensorWord x 1
  map_one' := tensorWord_one Z k
  map_zero' := by
    apply (coeff₂ Z k).injective
    funext p
    simp [tens]
  map_add' x y := by
    apply (coeff₂ Z k).injective
    funext p
    simp [tens,add_mul]
  map_mul' x y := by rw [tensorWord_mul,mul_one]
  commutes' r := by
    apply (coeff₂ Z k).injective
    funext p
    simp [Algebra.algebraMap_eq_smul_one,tens,mul_assoc]

def pureRight (Z : Type) [Fintype Z] (k : ℕ) : R₁ Z k →ₐ[ℝ] R₂ Z k where
  toFun x := tensorWord 1 x
  map_one' := tensorWord_one Z k
  map_zero' := by
    apply (coeff₂ Z k).injective
    funext p
    simp [tens]
  map_add' x y := by
    apply (coeff₂ Z k).injective
    funext p
    simp [tens,mul_add]
  map_mul' x y := by rw [tensorWord_mul,mul_one]
  commutes' r := by
    apply (coeff₂ Z k).injective
    funext p
    simp [Algebra.algebraMap_eq_smul_one,tens,mul_left_comm]

def left (Z : Type) [Fintype Z] (k : ℕ) : R₁ Z (k+k) →ₐ[ℝ] R₂ Z k :=
  (pureLeft Z k).comp (halfWord Z k)

def right (Z : Type) [Fintype Z] (k : ℕ) : R₁ Z (k+k) →ₐ[ℝ] R₂ Z k :=
  (pureRight Z k).comp (halfWord Z k)

@[simp] theorem coeff₂_left (x : R₁ Z (k+k)) (a b : Key Z k) :
    coeff₂ Z k (left Z k x) (a,b) = coeff₁ Z (k+k) x (widenWord a) * Jet.one Z k b := by
  change coeff₂ Z k (tensorWord (halfWord Z k x) 1) (a,b) = _
  rw [coeff₂_tensorWord,coeff₁_one,tens,coeff₁_halfWord]

@[simp] theorem coeff₂_right (x : R₁ Z (k+k)) (a b : Key Z k) :
    coeff₂ Z k (right Z k x) (a,b) = Jet.one Z k a * coeff₁ Z (k+k) x (widenWord b) := by
  change coeff₂ Z k (tensorWord 1 (halfWord Z k x)) (a,b) = _
  rw [coeff₂_tensorWord,coeff₁_one,tens,coeff₁_halfWord]

theorem left_mul_right (x y : R₁ Z (k+k)) :
    left Z k x * right Z k y = tensorWord (halfWord Z k x) (halfWord Z k y) := by
  change tensorWord (halfWord Z k x) 1 * tensorWord 1 (halfWord Z k y) = _
  rw [tensorWord_mul,mul_one,one_mul]

@[simp] theorem coeff₂_left_mul_right (x y : R₁ Z (k+k)) (a b : Key Z k) :
    coeff₂ Z k (left Z k x * right Z k y) (a,b) =
      coeff₁ Z (k+k) x (widenWord a) * coeff₁ Z (k+k) y (widenWord b) := by
  rw [left_mul_right,coeff₂_tensorWord,tens,coeff₁_halfWord,coeff₁_halfWord]

@[simp] theorem constant₂_left (x : R₁ Z (k+k)) :
    constant₂ Z k (left Z k x) = constant₁ Z (k+k) x := by
  simp [Jet.one]

@[simp] theorem constant₂_right (x : R₁ Z (k+k)) :
    constant₂ Z k (right Z k x) = constant₁ Z (k+k) x := by
  simp [Jet.one]

end LogRank.Square.Fast.Brook
