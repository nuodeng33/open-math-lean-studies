import FermatLaneMatrix

namespace FermatLane

def extract (i : Fin 20) : Word →ₗ[ℤ] ℤ := ∑ k, inverse i k • row k

theorem extract_one (i j : Fin 20) :
    extract i (unit (col j)) = if i = j then 1100 else 0 := by
  simpa only [extract, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    using inverse_row i j

theorem extract_free (i : Fin 20) (c : Fin 20 → ℤ) :
    extract i (free c) = c i * 1100 := by
  rw [free_value, map_sum]
  simp only [map_smul, extract_one, smul_eq_mul]
  simp

theorem extract_zero (x : Word) (hx : ∀ k, row k x = 0) (i : Fin 20) :
    extract i x = 0 := by
  simp [extract, LinearMap.sum_apply, hx]

theorem lift_off (x : Word) (hx : ∀ i, row i x = 0) : x ∈ enlarged := by
  obtain ⟨a,ha,c,rfl⟩ := decomposition x
  have hz : c = 0 := by
    ext i
    have hi : extract i (free c) = 0 := by
      apply extract_zero
      intro k
      have g := hx k
      rwa [map_add, show row k a = 0 from row_zero k ha, zero_add] at g
    rw [extract_free] at hi
    change c i = 0
    omega
  rwa [hz, map_zero, add_zero]

end FermatLane
