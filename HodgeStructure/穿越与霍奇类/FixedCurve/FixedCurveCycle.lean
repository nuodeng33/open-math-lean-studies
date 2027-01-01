import FixedCurveAdmissible

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

variable {D : Diagonal A S} {G : Lines S V}
  {F : Signs D G} {T : Transfer F.flip B Q} (C : Cycles T)

theorem sends_cycles {x : A} (hx : x ∈ C.src) : send T x ∈ C.tgt := by
  have hy : eta D x ∈ C.double :=
    C.double.sub_mem (C.double.sub_mem (C.d _ hx) (C.l _ hx)) (C.r _ hx)
  have hz : line G (eta D x) ∈ C.mid := C.mid.sub_mem (C.left _ hy) (C.right _ hy)
  exact C.tgt.smul_mem (2 : ℚ)⁻¹ (C.down _ (C.lift _ hz))

theorem recovers_cycles {q : Q} (hq : q ∈ C.tgt) : recover T q ∈ C.src := by
  have hz : fromBase T q ∈ C.mid := C.back _ (C.up _ hq)
  have hy : unline G (fromBase T q) ∈ C.double :=
    C.double.sub_mem (C.fst _ hz) (C.snd _ hz)
  exact C.src.smul_mem (8 : ℚ)⁻¹
    (C.src.sub_mem (C.src.sub_mem (C.t _ hy) (C.u _ hy)) (C.v _ hy))

theorem cycle_iff (x : A) : send T x ∈ C.tgt ↔ x ∈ C.src := by
  refine ⟨fun h => ?_,fun h => sends_cycles C h⟩
  simpa only [read_send] using recovers_cycles C h

end FixedCurve
