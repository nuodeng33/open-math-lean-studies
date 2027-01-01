import FixedCurveCycle

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

variable {D : Diagonal A S} {G : Lines S V}
  {F : Signs D G} {T : Transfer F.flip B Q} (C : Cycles T)

theorem difference_iff (x y : A) :
    send T x - send T y ∈ C.tgt ↔ x - y ∈ C.src := by
  rw [← map_sub,cycle_iff]

theorem preimage_cycles : C.tgt.comap (send T) = C.src :=
  Submodule.ext (fun x => cycle_iff C x)

theorem recover_all (h : ∀ x, send T x ∈ C.tgt) : C.src = ⊤ := by
  exact top_unique (fun x _ => (cycle_iff C x).mp (h x))

end FixedCurve
