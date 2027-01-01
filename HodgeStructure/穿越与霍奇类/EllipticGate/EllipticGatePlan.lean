import EllipticGateOutputs

namespace EllipticGate

variable {I H K : Type*} [Field K] [AddCommGroup H] [Module K H]
  (s : System K H I)
variable {T : Type*} [AddCommGroup T] [Module K T] (π : H →ₗ[K] T)

variable [CharZero K] (hker : ∀ i, full s i = LinearMap.ker π ⊓ joint s Set.univ)
include hker

theorem single_zero {i : I} {J : Set I} (hi : i ∉ J) {x : H}
    (hx : x ∈ reading s i) (hy : π x ∈ output s π J) : π x = 0 := by
  obtain ⟨y,hm,he⟩ := hy
  have hz : x - y ∈ LinearMap.ker π :=
    LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])
  have hh : x ∈ joint s Set.univ := part s (Set.mem_univ i) hx
  have hj : joint s J ≤ joint s Set.univ := iSup₂_le fun l _ => part s (Set.mem_univ l)
  have ht := invisible s _ hker i ⟨hz,(joint s Set.univ).sub_mem hh (hj hm)⟩
  have hl : s.L i y = 0 := test_absent s hi hm
  rw [map_sub,hl,sub_zero] at ht
  exact (erase_one s _ hker i hx ht).1

theorem recover_plan (survives : ∀ i, ∃ x ∈ reading s i, π x ≠ 0)
    {J D : Set I} : output s π J ≤ output s π D ↔ J ⊆ D := by
  refine ⟨?_,growing s π⟩
  intro hj i hi
  obtain ⟨x,hx,hn⟩ := survives i
  by_contra hz
  exact hn (single_zero s π hker hz hx (hj ⟨x,part s hi hx,rfl⟩))

theorem faithfulness (survives : ∀ i, ∃ x ∈ reading s i, π x ≠ 0) :
    Function.Injective (output s π) := by
  intro J D h
  exact Set.Subset.antisymm ((recover_plan s π hker survives).mp h.le)
    ((recover_plan s π hker survives).mp h.ge)

end EllipticGate
