import FixedCurveTests

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

variable {D : Diagonal A S} {G : Lines S V}
  {F : Signs D G} {T : Transfer F.flip B Q} (C : Cycles T)
variable {I : Type*} (R : Scan I Q C.tgt) (P : A ≃ₗ[ℚ] Module.Dual ℚ A)

def Matches : Prop :=
  ∀ x y, R.ambient (send T x) y = P x (recover T y)

def Projected : Prop :=
  ∀ x, send T x ∈ invisible R → ∀ y ∈ C.tgt, R.ambient (send T x) y = 0

def missedSource : Submodule ℚ A := (invisible R).comap (send T)

theorem missed (h : Matches C R P) {x : A} (hx : P x ∈ C.src.dualAnnihilator) :
    x ∈ missedSource C R := by
  change send T x ∈ invisible R
  apply zero_test
  intro y hy
  rw [h]
  exact (Submodule.mem_dualAnnihilator _).mp hx _ (recovers_cycles C hy)

theorem exact_failure (h : Matches C R P) (hP : Projected C R) (x : A) :
    x ∈ missedSource C R ↔ P x ∈ C.src.dualAnnihilator := by
  refine ⟨fun hx => ?_,missed C R P h⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro a ha
  have e := hP x hx _ (sends_cycles C ha)
  rwa [h, read_send] at e

end FixedCurve
