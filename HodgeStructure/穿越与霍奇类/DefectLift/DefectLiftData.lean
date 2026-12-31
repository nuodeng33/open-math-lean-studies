import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

namespace DefectLift

variable {A B C D E F G : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]

/-- Data in precisely the degrees used by the lifting problem. -/
structure Diagram (A B C D E F G : Type*)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] where
  d : A →+ B
  e : B →+ C
  h : C →+ D
  a : E →+ F
  b : F →+ G
  u : A →+ E
  v : B →+ F
  w : C →+ G
  ed : ∀ x, e (d x) = 0
  he : ∀ y, h (e y) = 0
  ba : ∀ z, b (a z) = 0
  vd : ∀ x, v (d x) = a (u x)
  we : ∀ y, w (e y) = b (v y)

variable (T : Diagram A B C D E F G)

def MonoTwo : Prop :=
  ∀ c, T.h c = 0 → (∃ y, T.b y = T.w c) → ∃ t, T.e t = c

def OntoOne : Prop :=
  ∀ y, T.b y = 0 → ∃ t s, T.e t = 0 ∧ T.v t + T.a s = y

def MonoOne : Prop :=
  ∀ t, T.e t = 0 → (∃ s, T.a s = T.v t) → ∃ x, T.d x = t

def OntoZero : Prop :=
  ∀ z, T.a z = 0 → ∃ x, T.d x = 0 ∧ T.u x = z

def MonoZero : Prop :=
  ∀ x, T.d x = 0 → T.u x = 0 → x = 0

def Closed (c : C) (y : F) : Prop :=
  T.h c = 0 ∧ T.b y = T.w c

def Correct (c : C) (y : F) (t : B) (s : E) : Prop :=
  T.e t = c ∧ T.v t + T.a s = y

def Solves : Prop :=
  ∀ c y, Closed T c y → ∃ t s, Correct T c y t s

def UniqueGauge : Prop :=
  ∀ c y t s t' s', Correct T c y t s → Correct T c y t' s' →
    ∃! x, T.d x = t-t' ∧ T.u x = s'-s

theorem compatible {c : C} {y : F} {t : B} {s : E} (a : Correct T c y t s) :
    Closed T c y := by
  rcases a with ⟨rfl,rfl⟩
  exact ⟨T.he _, by rw [map_add,T.ba,add_zero,T.we]⟩

end DefectLift
