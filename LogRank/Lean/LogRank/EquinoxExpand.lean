module

public import LogRank.EquinoxAlign

/-! Normalize an optimal factorization on both selected sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


open Moment
variable [Fintype H] [Fintype J] {x : X → H → ℝ} {y : Y → H → ℝ}

def expand (U : Finset X) (P : Matrix ↥U H ℝ) (i : X) : H → ℝ :=
  if hi : i ∈ U then √(U.card:ℝ) • P ⟨i,hi⟩ else 0

omit [Fintype H] in
theorem layer_expand (hu : U.Nonempty) (P : Matrix ↥U H ℝ) :
    layer U (expand U P) = P := by
  have hp := card_real hu
  apply Matrix.ext
  intro i j
  change ((√(U.card:ℝ))⁻¹ • expand U P i) j = P i j
  rw [expand,dite_eq_left i.2,inv_smul_smul₀ (by positivity : √(U.card:ℝ) ≠ 0)]

theorem expand_avg (hu : U.Nonempty) (P : Matrix ↥U H ℝ) :
    Moment.avg U (fun i => en (expand U P i)) = mass P := by
  rw [← layer_mass,layer_expand hu]

theorem expand_pair
    (P : Matrix ↥U H ℝ) (Q : Matrix ↥T H ℝ)
    (h : (nuclear (Paths.signed (cut f U T)))⁻¹ • Paths.signed (cut f U T) = P*Qᵀ)
    (i : X) (hi : i ∈ U) (j : Y) (hj : j ∈ T) :
    expand U P i ⬝ᵥ expand T Q j = (norm f U T)⁻¹ * Paths.signed f i j := by
  have he : P ⟨i,hi⟩ ⬝ᵥ Q ⟨j,hj⟩ =
      (nuclear (Paths.signed (cut f U T)))⁻¹ * Paths.signed f i j :=
    (congrArg (fun Z : Matrix ↥U ↥T ℝ => Z ⟨i,hi⟩ ⟨j,hj⟩) h).symm
  rw [expand,expand,dite_eq_left hi,dite_eq_left hj,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,he,norm,areaRoot,Fintype.card_coe,Fintype.card_coe,
    Real.sqrt_mul (by positivity),inv_div,div_eq_mul_inv]
  ring

end LogRank.Equinox
