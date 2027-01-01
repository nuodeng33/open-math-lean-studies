import FixedCurvePush

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

variable {D : Diagonal A S} {G : Lines S V}
  {F : Signs D G} {T : Transfer F.flip B Q} (C : Cycles T)
variable {I : Type*} (R : Scan I Q C.tgt) (L : Pairing T)
  (hL : Function.Bijective L.src) (he : R.ambient = L.tgt)

noncomputable def scaled (hL : Function.Bijective L.src) :=
  (LinearEquiv.ofBijective L.src hL).trans
    (LinearEquiv.smulOfNeZero ℚ (Module.Dual ℚ A) 4 (by decide))

include he in
theorem compare_forms : Matches C R (scaled L hL) := by
  intro x y
  rw [he,adj_pair]
  rfl

theorem multiplier (x y : A) : L.tgt (send T x) (send T y) = (4 : ℚ) • L.src x y := by
  rw [adj_pair,read_send]

end FixedCurve
