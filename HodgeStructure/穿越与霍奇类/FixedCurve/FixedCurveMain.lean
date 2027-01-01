import FixedCurveGenerate

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

variable {D : Diagonal A S} {G : Lines S V}
  {F : Signs D G} {T : Transfer F.flip B Q} (C : Cycles T)
variable {I : Type*} (R : Scan I Q C.tgt) (P : A ≃ₗ[ℚ] Module.Dual ℚ A)

theorem dual_image (h : Matches C R P) (hP : Projected C R) :
    (missedSource C R).map P.toLinearMap = C.src.dualAnnihilator := by
  apply Submodule.ext
  intro f
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (exact_failure C R P h hP x).mp hx
  intro hf
  obtain ⟨x,rfl⟩ := P.surjective f
  exact ⟨x,missed C R P h hf,rfl⟩

theorem dual_quotient (h : Matches C R P) (hP : Projected C R) :
    Nonempty ((missedSource C R) ≃ₗ[ℚ] Module.Dual ℚ (A ⧸ C.src)) :=
  ⟨(P.ofSubmodules _ _ (dual_image C R P h hP)).trans
    C.src.dualQuotEquivDualAnnihilator.symm⟩

theorem enough (h : Matches C R P)
    (separates : ∀ x, send T x ∈ invisible R → x = 0) : C.src = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply bot_unique
  intro f hf
  obtain ⟨x,rfl⟩ := P.surjective f
  rw [separates x (missed C R P h hf),map_zero]
  exact zero_mem _

theorem product (h : Matches C R P)
    (separates : ∀ x, send T x ∈ invisible R → x = 0) (x : A) :
    send T x ∈ C.tgt :=
  sends_cycles C (by rw [enough C R P h separates]; exact Submodule.mem_top)

end FixedCurve
