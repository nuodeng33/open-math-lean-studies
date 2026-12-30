module

public import LogRank.SquareSlotMass
public import LogRank.GaussianTable

/-! Two trace estimates for the forward and inverse updates on the space of columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Beacon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Compression
variable {X Y Z I : Type} {H j k u d m q r h : ℕ} {n a b t : ℝ}
variable [Fintype I] {A D : Matrix I I ℝ}

open Angle

theorem quad (ha : A.PosSemidef) (v : I → ℝ) :
    v ⬝ᵥ A *ᵥ v ≤ A.trace * en v ∧
    en (A *ᵥ v) ≤ A.trace * (v ⬝ᵥ A *ᵥ v) := by
  obtain ⟨M,hM,he⟩ := root_exists ha
  have h₁ : mass M = A.trace := by rw [mass,sym hM,he]
  have h₂ : v ⬝ᵥ A *ᵥ v = en (M *ᵥ v) := by rw [← he,← mulVec_mulVec,adj hM]; rfl
  rw [h₂,← h₁]
  refine ⟨Square.mass_cost M v,?_⟩
  rw [← he,← mulVec_mulVec]
  exact Square.mass_cost M _

theorem transport_form (A D : Matrix I I ℝ) (u : I → ℝ) :
    u ⬝ᵥ (Dᵀ*A*D) *ᵥ u = (D *ᵥ u) ⬝ᵥ A *ᵥ (D *ᵥ u) := by
  rw [Matrix.mul_assoc,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose,transpose_transpose]

theorem psd (ha : A.PosSemidef) (D : Matrix I I ℝ) :
    (Dᵀ*A*D).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using ha.conjTranspose_mul_mul_same D

theorem trace_nn (ha : A.PosSemidef) (D : Matrix I I ℝ) :
    0 ≤ (Dᵀ*A*D).trace := by
  obtain ⟨M,hM,he⟩ := root_exists ha
  have hm := mass_nn ((M*D)ᵀ)
  rwa [mass,transpose_transpose,transpose_mul,sym hM,Matrix.mul_assoc,
    ← Matrix.mul_assoc M,he,← Matrix.mul_assoc] at hm

theorem blend {u v : I → ℝ} (ha : 0 ≤ a) (hu : en u ≤ a^2) (hv : en v ≤ 1) :
    en (u+v) ≤ (a+1)^2 := by
  have hv' := (cs u v).trans (mul_le_mul hu hv (en_nn _) (sq_nonneg _))
  rw [mul_one] at hv'
  have hc := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) ha hv'
  change (u+v) ⬝ᵥ (u+v) ≤ _
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm v u]
  unfold en at hu hv
  linarith only [hu,hv,hc]

end LogRank.Beacon
