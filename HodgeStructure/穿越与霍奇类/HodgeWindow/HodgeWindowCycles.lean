import HodgeWindowExact

namespace HodgeWindow

variable {A : Type*} [AddCommGroup A] {P : Frame A}

variable (D : First P)

def boundaryMap : ambient D →+ A :=
  QuotientAddGroup.lift D.d.range D.d (by
    rintro _ ⟨x,rfl⟩
    exact D.square x)

abbrev cohom := (boundaryMap D).ker

theorem boundary_link (x : ambient D) :
    boundaryMap D (nextL D x) = P.L (boundaryMap D x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ y => exact D.link y

theorem col_ker {i : ℤ} {x : ambient D} (h : x ∈ column D i) : x ∈ cohom D := by
  obtain ⟨y,⟨_,hy⟩,rfl⟩ := (represents D).mp h
  exact hy

def shiftCoh : cohom D →+ cohom D :=
  ((nextL D).comp (cohom D).subtype).codRestrict (cohom D) (by
    intro x
    change boundaryMap D (nextL D x) = 0
    rw [boundary_link, show boundaryMap D x = 0 from x.property, map_zero])

theorem shift_iter (m : ℕ) (x : cohom D) :
    ((shiftCoh D)^[m] x : ambient D) = (nextL D)^[m] (x : ambient D) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg (nextL D) ih

end HodgeWindow
