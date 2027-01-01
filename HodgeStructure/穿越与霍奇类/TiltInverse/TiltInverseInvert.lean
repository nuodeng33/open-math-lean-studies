import TiltInverseExtend

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {S T : Module.End ℚ V} {A : Subalgebra ℚ (Module.End ℚ V)}
variable {ι : Type*} [Fintype ι]
variable {W D : ι → ℕ} {u : ι → ℕ → V} {r : ℕ}

def HasInverse (A : Subalgebra ℚ (Module.End ℚ V)) (E : Module.End ℚ V)
    (r : ℕ) (X : Submodule ℚ V) : Prop :=
  ∃ M ∈ A, (∀ x ∈ X, M ((E^r) x) = x) ∧ (∀ y ∈ X.map (E^r), (E^r) (M y) = y)

theorem obtain_inverse (he : E ∈ A) (hc : C ∈ A)
    (hu : ∀ j, Falls E C (W j) (u j)) (h : ∀ j, D j + r < W j) :
    HasInverse A E r (Inputs u D) := by
  obtain ⟨M,hm,hs⟩ := low_inverse he hc hu h
  exact ⟨M,hm,hs,also_high _ hs⟩

end TiltInverse
