import Mathlib.Algebra.Group.Hom.Basic

namespace Puncture

/-- A single degree of the relative exact sequence with its next arrow.
The map from the ordinary relative group is required to be injective. -/
structure Row (R E D T : Type*) [AddCommGroup R] [AddCommGroup E] [AddCommGroup D]
    [AddCommGroup T] where
  old : R →+ E
  mark : E →+ D
  test : D →+ T
  faithful : Function.Injective old
  left : ∀ e, mark e = 0 ↔ ∃ x, old x = e
  right : ∀ z, test z = 0 ↔ ∃ e, mark e = z

variable {R E D T F G : Type*}
  [AddCommGroup R] [AddCommGroup E] [AddCommGroup D]
  [AddCommGroup T] [AddCommGroup F] [AddCommGroup G]

structure Change (A : Row R E D T) (B : Row R F G T) where
  lift : E →+ F
  label : D →+ G
  old : ∀ x, lift (A.old x) = B.old x
  mark : ∀ e, B.mark (lift e) = label (A.mark e)
  test : ∀ z, B.test (label z) = A.test z

variable {A : Row R E D T} {B : Row R F G T} (f : Change A B)

theorem mark_old (a : Row R E D T) (x : R) : a.mark (a.old x) = 0 :=
  (a.left _).mpr ⟨x,rfl⟩

theorem test_mark (a : Row R E D T) (x : E) : a.test (a.mark x) = 0 :=
  (a.right _).mpr ⟨x,rfl⟩

theorem joint_zero (e : E) (he : f.lift e = 0) (hz : A.mark e = 0) : e = 0 := by
  obtain ⟨r,rfl⟩ := (A.left e).mp hz
  rw [f.old] at he
  have hr : r = 0 := B.faithful (by rw [he,map_zero])
  rw [hr,map_zero]

theorem joint_unique (x y : E) (he : f.lift x = f.lift y) (hz : A.mark x = A.mark y) :
    x = y := by
  apply sub_eq_zero.mp
  apply joint_zero f <;> rw [map_sub,sub_eq_zero] <;> assumption

theorem realize_pair (y : F) (z : D) (h : B.mark y = f.label z) :
    ∃ x, f.lift x = y ∧ A.mark x = z := by
  have ht : A.test z = 0 := by rw [← f.test,← h,test_mark B]
  obtain ⟨e,he⟩ := (A.right z).mp ht
  have ho : B.mark (y - f.lift e) = 0 := by rw [map_sub,f.mark,he,h,sub_self]
  obtain ⟨r,hr⟩ := (B.left _).mp ho
  exact ⟨A.old r + e, by rw [map_add,f.old,hr,sub_add_cancel],
    by rw [map_add,mark_old A,zero_add,he]⟩

theorem cartesian (y : F) (z : D) :
    B.mark y = f.label z ↔ ∃! x, f.lift x = y ∧ A.mark x = z := by
  constructor
  · intro h
    obtain ⟨x,hx,hz⟩ := realize_pair f _ _ h
    exact ⟨x,⟨hx,hz⟩,fun w hw =>
      joint_unique f w x (hw.1.trans hx.symm) (hw.2.trans hz.symm)⟩
  · rintro ⟨x,⟨rfl,rfl⟩,_⟩
    exact f.mark x

theorem lift_injective_iff : Function.Injective f.lift ↔ Function.Injective f.label := by
  constructor
  · intro hi z w h
    have ht : B.mark 0 = f.label (z-w) := by rw [map_zero,map_sub,h,sub_self]
    obtain ⟨x,⟨hx,hz⟩,_⟩ := (cartesian f _ _).mp ht
    have h0 : x = 0 := hi (by rw [hx,map_zero])
    apply sub_eq_zero.mp
    rw [← hz,h0,map_zero]
  · intro hi x y h
    apply joint_unique f _ _ h
    apply hi
    rw [← f.mark,← f.mark,h]

end Puncture
