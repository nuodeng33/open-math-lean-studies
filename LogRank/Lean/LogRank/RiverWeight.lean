module

public import LogRank.RiverMixed

/-! The mean squared cross correlation is controlled by the two self correlations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.River

open Finset Real
open scoped Classical
open Matrix Moment Angle Compression Equinox
variable {X Y H J Z W : Type} [Fintype H] [Fintype J] [Fintype Z] [Fintype W]
  {f : X → Y → Bool} {U : Finset X} {T : Finset Y}
  {x : X → H → ℝ} {y : Y → H → ℝ} {L c a b ε η : ℝ}
  {m n k r : ℕ}


theorem two_masses (P : Matrix Z H ℝ) (Q : Matrix J H ℝ) :
    mass (P * Qᵀ) = ((Pᵀ*P) * (Qᵀ*Q)ᵀ).trace := by
  rw [mass,transpose_mul,transpose_transpose,transpose_mul,transpose_transpose,
    Matrix.mul_assoc P,← Matrix.mul_assoc Qᵀ,← Matrix.mul_assoc P,trace_mul_comm,Matrix.mul_assoc Pᵀ]

theorem gram_mass (P : Matrix Z H ℝ) : mass (P * Pᵀ) = mass (Pᵀ*P) :=
  two_masses P P

theorem weight_trace (U : Finset X) (x : X → H → ℝ) :
    weight U x = mass ((layer U x)ᵀ * layer U x) := by
  rw [weight,mixed_matrix,gram_mass]

theorem cs (U : Finset X) (T : Finset Y) (x : X → H → ℝ) (y : Y → H → ℝ) :
    (mixed U T x y)^2 ≤ weight U x * weight T y := by
  rw [mixed_matrix,two_masses,weight_trace,weight_trace]
  exact trace_cauchy _ _

theorem weight_nn (U : Finset X) (x : X → H → ℝ) : 0 ≤ weight U x := by
  rw [weight_trace]
  exact mass_nn _

theorem short_both {D : Matrix J H ℝ} (h : Contractive D) (M : Matrix H H ℝ) :
    mass (D*M*Dᵀ) ≤ mass M := by
  rw [← mass_trans,transpose_mul,transpose_transpose]
  exact (short_left _ h _).trans ((mass_trans _).le.trans (short_left _ h _))

theorem weight_contract {D : Matrix J H ℝ} (h : Contractive D)
    (U : Finset X) (x : X → H → ℝ) :
    weight U (fun i => D *ᵥ x i) ≤ weight U x := by
  have he : (layer U (fun i => D *ᵥ x i))ᵀ = D*(layer U x)ᵀ := by
    ext j i
    change (√(U.card:ℝ))⁻¹ * (D j ⬝ᵥ x i) = D j ⬝ᵥ ((√(U.card:ℝ))⁻¹ • x i)
    rw [dotProduct_smul,smul_eq_mul]
  have ht := congrArg Matrix.transpose he
  rw [transpose_transpose,transpose_mul,transpose_transpose] at ht
  rw [weight_trace,weight_trace,he,ht,← Matrix.mul_assoc,Matrix.mul_assoc D]
  exact short_both h _

end LogRank.River
