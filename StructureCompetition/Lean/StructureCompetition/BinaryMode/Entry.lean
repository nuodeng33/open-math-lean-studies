module

public import StructureCompetition.BinaryMode.CubicDescent

/-! Coordinate estimates in the ambient space of all tensors. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ} {T U : Tensor m n}

theorem spectral_sq_le_energy (hn : 0<n) (T : Tensor m n) : spectral T ^ 2 ≤ energy T := by
  obtain ⟨u,v,h⟩ := exists_contact hn T
  exact sub_nonneg.mp ((contact_distance hn h) ▸ energy_nonneg (T - projection T u v))

theorem spectral_le_frobenius (hn : 0<n) (T : Tensor m n) : spectral T ≤ frobenius T := by
  exact (sq_le_sq₀ (spectral_nonneg hn T) (show 0≤frobenius T from Real.sqrt_nonneg _)).mp
    ((spectral_sq_le_energy hn T).trans_eq (frobenius_sq T).symm)

theorem spectral_sub_bound (hn : 0<n) (T U : Tensor m n) :
    spectral T ≤ spectral U + frobenius (T-U) := by
  obtain ⟨u,v,hu,hv,eq⟩ := exists_contact hn T
  rw [←eq]
  let z := u ⊗ₜ[ℝ] v
  have e : T z = U z + (T-U) z := by change _ = U z + (T z - U z);abel
  change ‖T z‖ ≤ _
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (test_le U hu hv)
    ((test_le (T-U) hu hv).trans (spectral_le_frobenius hn _)))

def entry (T : Tensor m n) (i : Fin m) (j : Fin 2) (k : Fin n) : ℝ :=
  ⟪standard m i,T (standard 2 j ⊗ₜ[ℝ] standard n k)⟫

theorem entry_bound (T : Tensor m n) (i : Fin m) (j : Fin 2) (k : Fin n) :
    |entry T i j k| ≤ spectral T := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(standard m).orthonormal.1 i,one_mul]
  exact test_le T ((standard 2).orthonormal.1 j) ((standard n).orthonormal.1 k)

theorem entry_dist (T U : Tensor m n) (i : Fin m) (j : Fin 2) (k : Fin n) :
    |entry T i j k-entry U i j k| ≤ frobenius (T-U) := by
  have h : entry T i j k-entry U i j k=entry (T-U) i j k := by
    unfold entry
    rw [←inner_sub_right]
    rfl
  rw [h]
  exact (entry_bound (T-U) i j k).trans (spectral_le_frobenius (Fin.pos k) _)

theorem entry_energy (T : Tensor m n) :
    energy T = ∑ j, ∑ k, ∑ i, entry T i j k ^ 2 := by
  rw [energy_products T (standard 2) (standard n),Fintype.sum_prod_type]
  simp only [entry,OrthonormalBasis.sum_sq_inner_right]

end
end StructureCompetition.BinaryMode
