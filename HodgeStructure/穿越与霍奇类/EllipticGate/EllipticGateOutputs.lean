import EllipticGateTwo

namespace EllipticGate

variable {I H K : Type*} [Field K] [AddCommGroup H] [Module K H]
  (s : System K H I)
variable {T : Type*} [AddCommGroup T] [Module K T] (π : H →ₗ[K] T)

def joint (J : Set I) : Submodule K H := ⨆ i ∈ J, reading s i
def output (J : Set I) : Submodule K T := (joint s J).map π

theorem part {J : Set I} {i : I} (hi : i ∈ J) :
    reading s i ≤ joint s J :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem growing {J D : Set I} (hs : J ⊆ D) : output s π J ≤ output s π D :=
  Submodule.map_mono (iSup₂_le (fun _ hi => part s (hs hi)))

theorem test_absent {J : Set I} {i : I} (hi : i ∉ J) :
    joint s J ≤ LinearMap.ker (s.L i) := by
  refine iSup₂_le fun j hj x hx => ?_
  exact foreign s (show j ≠ i from fun e => hi (e ▸ hj)) hx

theorem unit_reading (i : I) : output s π {i} = (reading s i).map π := by
  simp [output,joint]

end EllipticGate
