module

public import Mathlib.Data.ZMod.Basic

/-! Deletion of a vertex and its coboundary, with coefficients modulo two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Borsuk

abbrev Bit := ZMod 2
abbrev Cochain (X : Type) := List X → Bit

variable {X : Type}

@[simp] theorem twice (x : Bit) : x + x = 0 := by
  rw [← two_mul,show (2 : Bit) = 0 by decide,zero_mul]

def push (x : X) (g : Cochain X) : Cochain X := fun l => g (x :: l)

def cob : Cochain X → Cochain X
  | _, [] => 0
  | g, x :: l => g l + cob (push x g) l

@[simp] theorem cob_nil (g : Cochain X) : cob g [] = 0 := rfl

theorem cob_cons (g : Cochain X) (x : X) (l : List X) :
    cob g (x :: l) = g l + cob (push x g) l := rfl

@[simp] theorem push_add (x : X) (g h : Cochain X) : push x (g+h) = push x g + push x h := rfl

theorem push_cob (x : X) (g : Cochain X) : push x (cob g) = g + cob (push x g) := rfl

theorem cob_add (g h : Cochain X) : cob (g+h) = cob g + cob h := by
  funext l
  induction l generalizing g h with
  | nil => simp
  | cons x l ih =>
    rw [Pi.add_apply,cob_cons,cob_cons,cob_cons,push_add,ih]
    simp only [Pi.add_apply]
    ac_rfl

@[simp] theorem cob_zero : cob (0 : Cochain X) = 0 := by
  funext l
  induction l with
  | nil => rfl
  | cons x l ih => rw [cob_cons,show push x (0 : Cochain X) = 0 from rfl,ih]; simp

@[simp] theorem cob_cob (g : Cochain X) : cob (cob g) = 0 := by
  funext l
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    rw [cob_cons,push_cob,cob_add,Pi.add_apply,ih]
    simp

theorem cob_faces {g : Cochain X} {l : List X}
    (h : ∀ z : List X, z.Sublist l → z.length+1=l.length → g z = 0) :
    cob g l = 0 := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    rw [cob_cons,h l ((List.Sublist.refl l).cons x) rfl,zero_add]
    apply ih
    intro z hz hn
    exact h (x::z) (hz.cons_cons x) (by simp [hn])

variable [Neg X]

def antipode (g : Cochain X) : Cochain X := fun l => g (l.map Neg.neg)

@[simp] theorem antipode_add (g h : Cochain X) :
    antipode (g+h) = antipode g + antipode h := rfl

@[simp] theorem push_antipode (x : X) (g : Cochain X) :
    push x (antipode g) = antipode (push (-x) g) := rfl

theorem antipode_cob (g : Cochain X) : antipode (cob g) = cob (antipode g) := by
  funext l
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    change cob g (-x :: l.map Neg.neg) = _
    rw [cob_cons,cob_cons,push_antipode,← ih]
    rfl

end TensorFrontiers.TR19.Borsuk
