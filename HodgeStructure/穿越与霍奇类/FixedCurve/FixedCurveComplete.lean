import FixedCurveCompare

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

variable {D : Diagonal A S} {G : Lines S V}
  {F : Signs D G} {T : Transfer F.flip B Q} (C : Cycles T)
variable {I : Type*} (R : Scan I Q C.tgt) (L : Pairing T)
  (hL : Function.Bijective L.src) (he : R.ambient = L.tgt)

include he hL in
theorem recover_source (sep : ∀ x, send T x ∈ invisible R → x = 0) :
    C.src = ⊤ :=
  enough C R (scaled L hL) (compare_forms C R L hL he) sep

include he hL in
theorem original_defect (hp : Projected C R) :
    Nonempty ((missedSource C R) ≃ₗ[ℚ] Module.Dual ℚ (A ⧸ C.src)) :=
  dual_quotient C R (scaled L hL) (compare_forms C R L hL he) hp

include he hL in
theorem detection_iff (hp : Projected C R) :
    C.src = ⊤ ↔ ∀ x, send T x ∈ invisible R → x = 0 := by
  refine ⟨?_,recover_source C R L hL he⟩
  intro h x hx
  have eq := (exact_failure C R (scaled L hL) (compare_forms C R L hL he) hp x).mp hx
  rw [h, Submodule.dualAnnihilator_top, Submodule.mem_bot] at eq
  exact (scaled L hL).injective (eq.trans (map_zero _).symm)

end FixedCurve
