import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Subgroup.Map

namespace JetLift

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

def step (u : E →+ E) : ℕ → E →+ E
  | 0 => AddMonoidHom.id E
  | k+1 => u.comp (step u k)

@[simp] theorem step_zero (u : E →+ E) (x : E) : step u 0 x = x := rfl

theorem step_succ (u : E →+ E) (i : ℕ) (x : E) :
    step u (i+1) x = u (step u i x) := rfl

theorem step_natural (u : E →+ E) (v : F →+ F) (f : E →+ F)
    (comm : ∀ x, f (u x) = v (f x)) (i : ℕ) (x : E) :
    f (step u i x) = step v i (f x) := by
  induction i with
  | zero => rfl
  | succ i h => rw [step_succ,comm,h,step_succ]

theorem step_scalar (v : F →+ F) (N : ℕ) (hv : ∀ y, v y = N • y)
    (i : ℕ) (y : F) : step v i y = N^i • y := by
  induction i with
  | zero => rw [step_zero,Nat.pow_zero,one_nsmul]
  | succ i h => rw [step_succ,hv,h,Nat.pow_succ,mul_nsmul]

/-- One step of the Mayer-Vietoris descent on homotopy groups.
The first part and the intersection have a fixed involution. -/
structure Cut (E F P J : Type*) [AddCommGroup E] [AddCommGroup F]
    [AddCommGroup P] [AddCommGroup J] (u : E →+ E) (v : F →+ F) where
  face : E →+ P
  rest : E →+ F
  edge : J →+ E
  first : ∀ x, face (u x) = 0
  next : ∀ x, rest (u x) = v (rest x)
  overlap : ∀ y, u (edge y) = 0
  lifts : ∀ x, face x = 0 → rest x = 0 → ∃ y, edge y = x

variable {P J : Type*} [AddCommGroup P] [AddCommGroup J]
    {u : E →+ E} {v : F →+ F}

theorem cut_kill (D : Cut E F P J u v) (k : ℕ)
    (tail : ∀ y, step v (k+1) y = 0) (x : E) :
    step u (k+2) x = 0 := by
  have hl : D.face (step u (k+1) x) = 0 := D.first _
  have hr : D.rest (step u (k+1) x) = 0 :=
    (step_natural u v D.rest D.next _ _).trans (tail _)
  obtain ⟨y,hy⟩ := D.lifts _ hl hr
  rw [step_succ,← hy,D.overlap]

/-- Row zero is a single component. Row k describes k+1 components. -/
structure Strata (B C D : ℕ → Type*) [∀ k, AddCommGroup (B k)]
    [∀ k, AddCommGroup (C k)] [∀ k, AddCommGroup (D k)] where
  op : ∀ k, B k →+ B k
  one : ∀ x, op 0 x = 0
  cut : ∀ k, Cut (B (k+1)) (B k) (C k) (D k) (op (k+1)) (op k)

theorem all_killed {B C D : ℕ → Type*} [∀ k, AddCommGroup (B k)]
    [∀ k, AddCommGroup (C k)] [∀ k, AddCommGroup (D k)]
    (R : Strata B C D) (k : ℕ) (x : B k) : step (R.op k) (k+1) x = 0 := by
  induction k with
  | zero => exact R.one x
  | succ k h => exact cut_kill (R.cut k) k h x

end JetLift
