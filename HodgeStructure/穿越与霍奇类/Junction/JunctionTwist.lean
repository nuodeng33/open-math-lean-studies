import JunctionSize

noncomputable section

namespace StarGlue

open Module

variable {K I Z J : Type*} [Field K] [Fintype Z] [Nonempty Z]
  {a : Z → (I → K) →ₗ[K] K} {b : Z → I → K}

theorem kill_centre (hs : SimpleStar a b) (B : (I → K) →ₗ[K] (J → K))
    (he : ∀ z, B (b z) = 0) : B = 0 := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,hx⟩ := LinearMap.range_eq_top.mp (joint_range hs) v
  rw [← hx]
  change B (∑ z, x z • b z) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun z _ => by rw [map_smul,he,smul_zero]

omit [Fintype Z] [Nonempty Z] in
theorem cycles_return_nonzero [Nonempty I] (hs : SimpleStar a b) (z : Z) :
    ∃ v, a z v • b z ≠ 0 := by
  by_contra! hn
  apply rows_live hs z
  apply LinearMap.ext
  intro v
  exact (smul_eq_zero.mp (hn v)).resolve_right (cols_live hs z)

variable (K) [CharZero K]

theorem full_table {d : ℕ} (hd : 2 ≤ d) :
    ∃ (a : Fin (4*d) → (Fin d → K) →ₗ[K] K) (b : Fin (4*d) → Fin d → K),
       Returns a b ∧ SimpleStar a b ∧
       (∀ z, ∃ v, a z v • b z ≠ 0) ∧
       (∀ B : (Fin d → K) →ₗ[K] (Fin d → K), (∀ z, B (b z) = 0) → B = 0) ∧
       12*d + 3*(4*d) = 24*d := by
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have : Nonempty (Fin (4*d)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨⟨a,b,hr,hs⟩,he⟩ := balanced K hd
  exact ⟨a,b,hr,hs,cycles_return_nonzero hs,kill_centre hs,he⟩

end StarGlue
