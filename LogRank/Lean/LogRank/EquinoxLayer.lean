module

public import LogRank.EquinoxPick

/-! Scale the rows of a restricted list so that squared mass is its mean squared norm. -/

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

def layer (U : Finset X) (x : X → H → ℝ) : Matrix ↥U H ℝ :=
  Matrix.of fun i => (√(U.card:ℝ))⁻¹ • x i

theorem layer_mass (U : Finset X) (x : X → H → ℝ) :
    mass (layer U x) = Moment.avg U (fun i => en (x i)) := by
  rw [mass_rows,Moment.avg,← Finset.sum_attach U (fun i => en (x i)),Finset.sum_div]
  change (∑ i : ↥U, en ((√(U.card:ℝ))⁻¹ • x i)) = ∑ i : ↥U, en (x i) / (U.card:ℝ)
  refine sum_congr rfl fun i _ => ?_
  rw [Square.en_factor,inv_pow,Real.sq_sqrt (by positivity),div_eq_inv_mul]

theorem layer_test (U : Finset X) (x : X → H → ℝ) (D : Matrix J H ℝ) :
    mass (D * (layer U x)ᵀ) = Moment.avg U (fun i => test D (x i)) := by
  have he : (D * (layer U x)ᵀ)ᵀ = layer U (fun i => D *ᵥ x i) := by
    ext i j
    change (D j ⬝ᵥ ((√(U.card:ℝ))⁻¹ • x i)) =
      (√(U.card:ℝ))⁻¹ * (D j ⬝ᵥ x i)
    rw [dotProduct_smul,smul_eq_mul]
  rw [← mass_trans,he,layer_mass]
  rfl

theorem layer_mul (h : ∀ i ∈ U, ∀ j ∈ T, x i ⬝ᵥ y j = c * Paths.signed f i j) :
    layer U x * (layer T y)ᵀ = (c / areaRoot ↥U ↥T) • Paths.signed (cut f U T) := by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,areaRoot,Fintype.card_coe,Fintype.card_coe,
    Real.sqrt_mul (by positivity)]
  change ((√(U.card:ℝ))⁻¹ • x i) ⬝ᵥ ((√(T.card:ℝ))⁻¹ • y j) =
    _ * Paths.signed f i j
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,h i i.2 j j.2,
    div_eq_mul_inv,mul_inv]
  ring

end LogRank.Equinox
