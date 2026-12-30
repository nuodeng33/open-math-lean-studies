import KSFinalLFull

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



variable (F : FamilyData K d)

theorem square_mem {A : QMat} (ha : ∀ i, typeTwo d (F.x i) (F.y i) A) :
    halfWedge A∈F.products := by
  have hp : product A A ∈ F.products := Submodule.subset_span ⟨A,A,ha,ha,rfl⟩
  have he : (2:ℚ)⁻¹ • product A A = halfWedge A := by
    funext i j k l
    simp only [product_entry,halfWedge,Pi.smul_apply,smul_eq_mul]
    ring
  rw [← he]
  exact F.products.smul_mem _ hp

theorem low_omega [Nonempty I] [FiniteDimensional ℚ (Bundle K)] (hd : 0<d)
    (h : Module.finrank ℚ (Bundle K) ≤ 2) : observedQ∈F.products := by
  obtain ⟨Q⟩ := adapted_exists hd F h
  rw [Q.full_packet hd.ne']
  refine F.products.add_mem (F.products.smul_mem _ (square_mem F ?_))
    (F.products.add_mem ?_ Q.moving_mem)
  · exact fun i => marked_type (F.orthogonal i)
  · rw [Block.pack]
    apply Submodule.sum_mem
    intro j _
    exact F.products.smul_mem _ (square_mem F (Q.fixed_type j))

theorem low_free [Nonempty I] [FiniteDimensional ℚ (Bundle K)] (hd : 0<d)
    (h : Module.finrank ℚ (Bundle K) ≤ 2) :
    observedQ∈F.products ∧ zL ℚ∈F.products ∧ wanted d∈F.maps := by
  have he := low_omega F hd h
  refine ⟨he,?_,F.free_of_divisors hd.ne' he⟩
  rw [raw_entry]
  exact F.products.add_mem (F.products.smul_mem _ he)
    (F.products.smul_mem _ (square_mem F (fun i => chi_type (F.orthogonal i))))

theorem common_threshold [Nonempty I] [Finite I] (K : I → IntermediateField ℚ ℝ)
    (hd : 0<d) :
    ((∃ F : FamilyData K d, F.sharp) ↔ enough₃ (Bundle K)) ∧
    ((∃ F : FamilyData K d, observedQ∉F.products) ↔ enough₃ (Bundle K)) ∧
    ((∃ F : FamilyData K d, zL ℚ∉F.products) ↔ enough₃ (Bundle K)) := by
  have h₁ : (∃ F : FamilyData K d, F.sharp) ↔ enough₃ (Bundle K) := by
    refine ⟨?_,three_enough _ hd⟩
    rintro ⟨G,hG⟩ hf
    by_contra! h
    exact hG.2.1 (low_omega G hd (by omega))
  refine ⟨h₁,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨G,hG⟩ hf
    by_contra! h
    exact hG (low_omega G hd (by omega))
  · intro h
    obtain ⟨G,hG⟩ := h₁.mpr h
    exact ⟨G,hG.2.1⟩
  · rintro ⟨G,hG⟩ hf
    by_contra! h
    exact hG (low_free G hd (by omega)).2.1
  · intro h
    obtain ⟨G,hG⟩ := h₁.mpr h
    exact ⟨G,hG.2.2.1⟩

end Low
end
end KSFinal
