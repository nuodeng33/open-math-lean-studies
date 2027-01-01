import ResidueFrameSurface
import Mathlib.Tactic.Abel

namespace ResidueFrame

variable {V : Type*} [AddCommGroup V]

abbrev Ser (V : Type*) := ℕ → V

def shift (x : Ser V) : Ser V
  | 0 => 0
  | i+1 => x i

def unitAt (v : V) : Ser V
  | 0 => v
  | _+1 => 0

def dropFirst (x : Ser V) : Ser V := fun i => x (i+1)

theorem front (x : Ser V) :
    x=unitAt (x 0)+shift (dropFirst x) := by
  ext i
  cases i <;> simp [unitAt,shift,dropFirst]

theorem shift_inj : Function.Injective (shift : Ser V → Ser V) := by
  intro x y h
  exact funext fun i => congrFun h (i+1)

theorem shift_sub (x y : Ser V) : shift (x-y)=shift x-shift y := by
  ext i
  cases i <;> simp [shift]

theorem const_shift (x : Ser V) (u : V) :
    x 0=u → x=unitAt u+shift (dropFirst x) := by
  rintro rfl
  exact front _

def subst (N : V →+ V) : ℕ → (Ser V →+ V)
  | 0 => 0
  | e+1 => {
      toFun := fun x => x 0 + N (subst N e (dropFirst x))
      map_zero' := by simp [show dropFirst (0 : Ser V)=0 from rfl]
      map_add' := by
        intro x y
        rw [show dropFirst (x+y)=dropFirst x+dropFirst y from rfl]
        simp only [map_add,Pi.add_apply]
        abel
    }

variable {N : V →+ V} {e : ℕ}

def Killed (N : V →+ V) (e : ℕ) := ∀ v, N^[e] v=0

theorem sub_diff (N : V →+ V) (e : ℕ) (x : Ser V) :
    subst N (e+1) x = subst N e x + N^[e] (x e) := by
  induction e generalizing x with
  | zero => simp [subst]
  | succ e h =>
    change x 0+N (subst N (e+1) (dropFirst x)) =
      (x 0+N (subst N e (dropFirst x))) + _
    rw [h,map_add,Function.iterate_succ_apply',add_assoc]
    rfl

theorem recurrence (h : Killed N e) (x : Ser V) :
    subst N e x = x 0+N (subst N e (dropFirst x)) := by
  have z := sub_diff N e x
  rw [h,add_zero] at z
  exact z.symm

end ResidueFrame
