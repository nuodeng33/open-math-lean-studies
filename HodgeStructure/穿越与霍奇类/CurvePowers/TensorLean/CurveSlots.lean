import CurveDeletion
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.Abel

/-! Slot differences over an arbitrary abelian group, including 2-torsion. -/
namespace CurveTensor
variable {I V B : Type*} [AddCommGroup V] [AddCommGroup B] [DecidableEq I]

abbrev Forms (I V B : Type*) := (I → V) → B

def jump (i : I) (a : V) : Forms I V B →+ Forms I V B :=
  AddMonoidHom.mk' (fun F x => F (x + Pi.single i a) - F x)
    (by intro f g; funext x; simp only [Pi.add_apply]; abel)

theorem jump_apply (i : I) (a : V) (F : Forms I V B) (x : I → V) :
    jump i a F x = F (x + Pi.single i a) - F x := rfl

theorem jump_comm (i j : I) (a b : V) (F : Forms I V B) :
    jump i a (jump j b F) = jump j b (jump i a F) := by
  funext x
  simp only [jump_apply]
  rw [add_right_comm x (Pi.single i a) (Pi.single j b)]
  abel

def Separate (F : Forms I V B) : Prop :=
  ∀ (i : I) (a b : V), jump i a (jump i b F) = 0

def Absent (F : Forms I V B) (i : I) : Prop :=
  ∀ a : V, jump i a F = 0

def Vanishes (F : Forms I V B) (i : I) : Prop :=
  ∀ x : I → V, x i = 0 → F x = 0

theorem slot_update (x : I → V) (i : I) (a : V) :
    x + Pi.single i a = Function.update x i (x i + a) := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem jump_multi (F : MultilinearMap (RingHom.id ℤ) (fun _ : I => V) B)
    (i : I) (a : V) (x : I → V) :
    jump i a F x = F (Function.update x i a) := by
  rw [jump_apply, slot_update, F.map_update_add, Function.update_eq_self]
  abel

theorem separate_multi (F : MultilinearMap (RingHom.id ℤ) (fun _ : I => V) B) :
    Separate (F : Forms I V B) := by
  intro i a b
  funext x
  rw [jump_apply, jump_multi, jump_multi, slot_update, Function.update_idem]
  simp

theorem jump_separate {F : Forms I V B} (hf : Separate F) (i : I) (a : V) :
    Separate (jump i a F) := by
  intro j b c
  rw [jump_comm j i c a, jump_comm j i b a, hf, map_zero]

theorem offset_additive {F : Forms I V B} (hf : Separate F) (i : I) (a b : V) :
    jump i (a+b) F = jump i a F + jump i b F := by
  have h : jump i (a+b) F =
      jump i a F + jump i b F + jump i a (jump i b F) := by
    funext x
    simp only [Pi.add_apply, jump_apply, Pi.single_add, add_assoc]
    abel
  rw [h, hf, add_zero]

def slope {F : Forms I V B} (hf : Separate F) (i : I) : V →+ Forms I V B :=
  AddMonoidHom.mk' (fun a => jump i a F) (offset_additive hf i)

theorem jump_scale {F : Forms I V B} (hf : Separate F) (i : I) (n : ℤ) (a : V) :
    jump i (n • a) F = n • jump i a F :=
  map_zsmul (slope hf i) n a

theorem jump_annihilates {F : Forms I V B} {i : I} (h : Absent F i) (j : I) (b : V) :
    Absent (jump j b F) i := by
  intro a
  rw [jump_comm i j a b, h, map_zero]

theorem jump_vanishes {F : Forms I V B} {i j : I}
    (h : Vanishes F i) (hij : i ≠ j) (b : V) :
    Vanishes (jump j b F) i := by
  intro x hx
  rw [jump_apply, h _ (by simp [hx,hij]), h _ hx, sub_self]

end CurveTensor
