module

public import LogRank.AurigaBase

/-! Arbitrary scalar factors on the output, distinguished input and remaining word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Auriga

open Real Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J L H D Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype H]
    [Fintype D] [Fintype Z]
    {d h n N : ℕ} {a t κ τ U V W : ℝ}

variable {u v ρ k : I → ℝ} {z : J → ℝ}
    {A : Matrix I (I × J) ℝ} {c : ℝ}

omit [Fintype I] [Fintype J] in
theorem kron_diag (u : I → ℝ) (z : J → ℝ) :
    kronecker (diagonal u) (diagonal z) =
      diagonal (fun p : I × J => u p.1 * z p.2) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change (diagonal u i k)*(diagonal z j l) = _
  simp [diagonal_apply,ite_mul,mul_ite,ite_and]
  split_ifs <;> rfl

theorem scaled_matrix (A : Matrix I (I × J) ℝ) (u v : I → ℝ) (z : J → ℝ) :
    scaled A u v z = diagonal u * A * kronecker (diagonal v) (diagonal z) := by
  rw [kron_diag]
  ext i ⟨j,k⟩
  rw [scaled_apply,mul_diagonal,diagonal_mul]
  ring

omit [Fintype I] [Fintype J] in
theorem mask_scaled (S F : Finset I) (A : Matrix I (I × J) ℝ)
    (u v : I → ℝ) (z : J → ℝ) :
    Thermo.mask S F (scaled A u v z) = scaled (Thermo.mask S F A) u v z := by
  ext i ⟨j,k⟩
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ F <;> simp [Thermo.mask,scaled,hi,hj]

theorem diagonal_cost (hu : ∀ i, |u i| ≤ U) :
    Cost (diagonal u) (U^2) := by
  intro x
  rw [en_sum,en_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu i) 2

theorem scaled_cost (h : Cost A (c^2)) (hu : ∀ i, |u i| ≤ U)
    (hv : ∀ i, |v i| ≤ V) (hz : ∀ i, |z i| ≤ W) :
    Cost (scaled A u v z) ((c*U*V*W)^2) := by
  rw [scaled_matrix]
  have hc := (diagonal_cost hu).comp h (sq_nonneg _)
  have hk := (diagonal_cost hv).kron (diagonal_cost hz) (sq_nonneg _)
  exact (hc.comp hk (by positivity)).weaken (le_of_eq (by ring))

theorem scaled_turns (h : Thermo.Turns A ρ k (c^2)) (hu : ∀ i, |u i| ≤ U)
    (hv : ∀ i, |v i| ≤ V) (hz : ∀ i, |z i| ≤ W) :
    Thermo.Turns (scaled A u v z) ρ k ((c*U*V*W)^2) := by
  intro a ha ha' S F hs hf
  rw [mask_scaled,scaled_matrix,ChainBound.rotate,diagonal_transpose,diagonal_transpose]
  have hc := (diagonal_cost hv).comp (h a ha ha' S F hs hf) (sq_nonneg _)
  have hk := (diagonal_cost hz).kron (diagonal_cost hu) (sq_nonneg _)
  exact (hc.comp hk (by positivity)).weaken (le_of_eq (by ring))

end LogRank.Auriga
