import OpenMatchAnchor

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

def Keeps (D : System ι M) (z : ι) (U : Submodule ℚ M) : Prop :=
  ∀ {i j}, z ≠ i → z ≠ j → ∀ v ∈ U, D.cap i j v ∈ U

def Saved (U : Submodule ℚ M) (L : M →ₗ[ℚ] M) : Prop :=
  ∀ v ∈ U, L v ∈ U

variable {z : ι} {L : M →ₗ[ℚ] M} {U : Submodule ℚ M}

theorem preserve {D : System ι M} (hd : Keeps D z U) (hL : Saved U L)
    (hz : z ∈ dropPair s x y) : Saved U (L.comp (D.cap x y)) := by
  obtain ⟨_,h1,h2⟩ := dropped.mp hz
  exact fun v hv => hL _ (hd h1 h2 v hv)

end OpenMatch
