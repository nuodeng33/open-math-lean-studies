import PunctureEquality
noncomputable section
namespace Puncture

open Module LinearMap

variable {K A D C J : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup D] [Module K D]
  [AddCommGroup C] [Module K C] [AddCommGroup J] [Module K J]

variable {ν : A →ₗ[K] J} {j : D →ₗ[K] C} {δ : LinearMap.ker j →ₗ[K] J}


/-- A fixed element and one additional column for each basis direction.
The equations only concern differences of columns with the same image. -/
def Shared {ι : Type*} (ν : A →ₗ[K] J) (j : D →ₗ[K] C) (δ : LinearMap.ker j →ₗ[K] J)
    (b : ι → A) (col : Option ι → D) : Prop :=
  j (col none) ≠ 0 ∧ ∀ i, ∃ h : col (some i) - col none ∈ LinearMap.ker j,
      δ ⟨_,h⟩ = ν (b i)

variable {ι : Type*} {b : ι → A} {col : Option ι → D}

theorem common_label (h : Shared ν j δ b col) (i : ι) :
    j (col (some i)) = j (col none) := by
  obtain ⟨hh,_⟩ := h.2 i
  exact sub_eq_zero.mp ((map_sub j _ _).symm.trans (LinearMap.mem_ker.mp hh))

theorem used (h : Shared ν j δ b col) : j ≠ 0 := by
  intro hz
  exact h.1 (by rw [hz]; rfl)

theorem shared_covers (h : Shared ν j δ b col)
    (hs : Submodule.span K (Set.range b) = ⊤) : Covers ν j δ := by
  have hle : Submodule.span K (Set.range b) ≤
      (LinearMap.range δ).comap ν := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨hz,he⟩ := h.2 i
    exact ⟨⟨_,hz⟩,he⟩
  rw [hs] at hle
  exact ranges.mpr (LinearMap.range_le_iff_comap.mpr (top_unique hle))

theorem shared_basis {b : Basis ι K A} (h : Shared ν j δ b col) : Covers ν j δ :=
  shared_covers h b.span_eq

theorem shared_exact [Module.Finite K D] {b : Basis ι K A}
    (hi : Function.Injective ν) (h : Shared ν j δ b col)
    (hs : finrank K D = finrank K A + 1) :
    (∀ a : A, ∃! z, δ z = ν a) ∧
    (∀ z : LinearMap.ker j, ∃! a, ν a = δ z) :=
  ⟨sharp_forward (used h) hi (shared_basis h) hs,sharp_backward (used h) hi (shared_basis h) hs⟩

end Puncture
