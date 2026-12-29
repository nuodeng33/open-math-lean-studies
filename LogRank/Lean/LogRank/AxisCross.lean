module

public import LogRank.AxisLayout

/-! Remove the rank used by the original columns. The remainder admits an additive residual on every row block. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Axis

open Finset Matrix Module Switchboard LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q a b c d h k m n r p : ℕ}

abbrev Test (s q : ℕ) (X : Type) := Input s q X × Fin q × X

def line (x₀ : X) (i : Fin q) (x : X) : Fin q → X := Function.update (fun _ => x₀) i x

def cross (s q : ℕ) (x₀ : X) : (Input s q X → ℝ) →ₗ[ℝ] (Test s q X → ℝ) where
  toFun w p :=
    w (p.1.1,Function.update p.1.2 p.2.1 p.2.2) -
    w (p.1.1,Function.update p.1.2 p.2.1 x₀) -
    (w (p.1.1,line x₀ p.2.1 p.2.2) - w (p.1.1,fun _ => x₀))
  map_add' u v := by ext; simp only [Pi.add_apply]; ring
  map_smul' a u := by ext; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem vanish (x₀ : X) (f : X → Y → Bool) (z : Query s q Y) :
    cross s q x₀ ((bitMatrix (bundle s q f)).col z) = 0 := by
  funext p
  by_cases h : z.1 p.1.1 = p.2.1
  · simp [cross,line,bundle,h,Matrix.col]
    exact sub_eq_zero.mpr rfl
  simp [cross,line,bundle,Function.update_of_ne h,Matrix.col]
  exact sub_eq_zero.mpr rfl
variable {f : X → Y → Bool} {g : Input s q X → B → Bool} {e : Query s q Y → B}

def Split (g : Input s q X → B → Bool) (x₀ : X) (a : ℕ)
    (R : Matrix (Input s q X) B ℝ) [Fintype B] : Prop :=
  R.rank ≤ a ∧ (∀ u z, |R u z| ≤ a) ∧ ∀ z, cross s q x₀ ((bitMatrix g - R).col z) = 0

theorem Includes.split [Fintype X] [Fintype Y] [Fintype B] (he : Includes f g e)
    (x₀ : X) (hr : (bitMatrix g).rank ≤ (bitMatrix (bundle s q f)).rank + a) :
    ∃ R, Split g x₀ a R := by
  have hm : (bitMatrix g).submatrix id e = bitMatrix (bundle s q f) := by ext; simp [he _ _]
  have ho (v) : (bitMatrix g).col (e v) = (bitMatrix (bundle s q f)).col v :=
    congrArg (fun M => M.col v) hm
  have h := excess (bitMatrix g) e (cross s q x₀) (fun v => by rw [ho]; exact vanish _ _ _)
  rw [hm] at h
  exact lift_rank g (cross s q x₀) (by omega : (answers (bitMatrix g) (cross s q x₀)).rank ≤ a)

end LogRank.Axis
