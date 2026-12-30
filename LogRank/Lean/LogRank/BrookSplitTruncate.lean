module

public import LogRank.BrookWordSingle
public import LogRank.JetAdvLift

/-! Restriction to half the truncation retains all masks of every surviving word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Moment Jet
open scoped Classical

variable {Z : Type} {k : ℕ}

def widenWord (a : Key Z k) : Key Z (k+k) :=
  ⟨a.val, a.property.trans (Nat.le_add_right _ _)⟩

def joinWord (a b : Key Z k) : Key Z (k+k) :=
  ⟨a.val ++ b.val, by rw [List.length_append]; exact Nat.add_le_add a.property b.property⟩

@[simp] theorem widenWord_empty (Z : Type) (k : ℕ) :
    widenWord (empty Z k) = empty Z (k+k) := rfl

@[simp] theorem widenWord_eq_empty {i : Key Z k} :
    widenWord i = empty Z (k+k) ↔ i = empty Z k :=
  ⟨fun h => Subtype.ext (congrArg (fun j : Key Z (k+k) => j.val) h),fun h => by rw [h,widenWord_empty]⟩

@[simp] theorem joinWord_empty_left (b : Key Z k) :
    joinWord (empty Z k) b = widenWord b := rfl

@[simp] theorem joinWord_empty_right (a : Key Z k) :
    joinWord a (empty Z k) = widenWord a := Subtype.ext (List.append_nil _)

@[simp] theorem joinWord_eq_empty {a b : Key Z k} :
    joinWord a b = empty Z (k+k) ↔ a = empty Z k ∧ b = empty Z k := by
  rw [← length_nil_iff,← length_nil_iff,← length_nil_iff]
  simp only [joinWord,List.length_append,Nat.add_eq_zero_iff]

variable [Fintype Z]

theorem mix_widen (u v : Key Z (k+k) → ℝ) (a : Key Z k) :
    mix u v (widenWord a) =
    mix (fun i => u (widenWord i)) (fun i => v (widenWord i)) a := by
  rw [mix_read]
  change splitSum a.val _ = _
  rw [← cut_read]
  have hh (x : Key Z (k+k) → ℝ) (i : Key Z k) : peek x i.val = x (widenWord i) :=
    peek_val x (widenWord i)
  simp only [hh]
  rfl

def halfWord (Z : Type) [Fintype Z] (k : ℕ) : R₁ Z (k+k) →ₐ[ℝ] R₁ Z k where
  toFun x := (coeff₁ Z k).symm fun i => coeff₁ Z (k+k) x (widenWord i)
  map_one' := by
    apply (coeff₁ Z k).injective
    rw [LinearEquiv.apply_symm_apply,coeff₁_one,coeff₁_one]
    funext i
    simp [Jet.one]
  map_zero' := by simp; rfl
  map_add' x y := by
    apply (coeff₁ Z k).injective
    simp only [map_add,LinearEquiv.apply_symm_apply]
    rfl
  map_mul' x y := by
    apply (coeff₁ Z k).injective
    simp only [coeff₁_mul,LinearEquiv.apply_symm_apply]
    exact funext (mix_widen _ _)
  commutes' r := by
    apply (coeff₁ Z k).injective
    simp only [LinearEquiv.apply_symm_apply,Algebra.algebraMap_eq_smul_one,map_smul,coeff₁_one]
    funext i
    simp [Jet.one]

@[simp] theorem coeff₁_halfWord (x : R₁ Z (k+k)) (a : Key Z k) :
    coeff₁ Z k (halfWord Z k x) a = coeff₁ Z (k+k) x (widenWord a) :=
  congrFun ((coeff₁ Z k).apply_symm_apply _) a

end LogRank.Square.Fast.Brook
