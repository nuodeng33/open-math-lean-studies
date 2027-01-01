import FixedCurveInject

namespace FixedCurve

variable {A Q I : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup Q] [Module ℚ Q]

structure Scan (I : Type*) (Q : Type*) [AddCommGroup Q] [Module ℚ Q]
    (C : Submodule ℚ Q) where
  restricted : I → Submodule ℚ (Module.Dual ℚ Q)
  ambient : Q →ₗ[ℚ] Module.Dual ℚ Q
  lifts : ∀ i δ, δ ∈ restricted i → ∃ y ∈ C, ∀ q, δ q = ambient q y

variable {C : Submodule ℚ Q} (R : Scan I Q C)

def invisible : Submodule ℚ Q :=
  ⨅ i, (R.restricted i).dualCoannihilator

theorem vanishes (q : Q) :
    q ∈ invisible R ↔ ∀ i, ∀ f ∈ R.restricted i, f q = 0 := by
  simp only [invisible,Submodule.mem_iInf,Submodule.mem_dualCoannihilator]

theorem zero_test {q : Q} (h : ∀ y ∈ C, R.ambient q y = 0) : q ∈ invisible R := by
  apply (vanishes R q).mpr
  intro i f hf
  obtain ⟨y,hy,he⟩ := R.lifts i f hf
  rw [he,h y hy]

end FixedCurve
