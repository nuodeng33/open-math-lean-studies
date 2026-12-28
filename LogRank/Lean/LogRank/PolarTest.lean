module

public import LogRank.BalancedFactors

/-! Trace norm duality over rectangular matrices. The row
contraction condition is chosen to allow concatenation of tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}


def PolarTest (U : Matrix I J ℝ) : Prop :=
  ∀ {Z : Type} [Fintype Z] (B : Matrix Z I ℝ), mass (B*U) ≤ mass B

theorem PolarTest.of_projection {U : Matrix I J ℝ}
    (hi : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ) : PolarTest U := by
  intro Z _ B
  let P := U * Uᵀ
  have he : Pᵀ = P := by unfold P; rw [transpose_mul,transpose_transpose]
  have hh : P*P = P := hi
  have hx := mass_drop (V := P) B (by rw [he,hh,hh])
  rw [mass,transpose_mul,he,← Matrix.mul_assoc,Matrix.mul_assoc B P,hh] at hx
  rw [mass,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc B U]
  exact hx

theorem nuclear_nn (M : Matrix I J ℝ) : 0 ≤ nuclear M := by
  obtain ⟨_,_,B,_,_,hb,_⟩ := nuclear_factors M
  exact (mass_nn B).trans_eq hb

theorem polar_test_exists (M : Matrix I J ℝ) :
    ∃ U : Matrix I J ℝ, PolarTest U ∧ (M*Uᵀ).trace = nuclear M := by
  classical
  have hx : (M*Mᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose M
  let P := Classical.choose (root_exists hx)
  obtain ⟨hp,he⟩ : P.PosSemidef ∧ P*P = M*Mᵀ := Classical.choose_spec (root_exists hx)
  obtain ⟨L,hl,hk,hcomm⟩ := inverse_range hp
  let U := L*M
  have hu : U*Uᵀ = L*P := by
    unfold U
    rw [transpose_mul,hl,← Matrix.mul_assoc,Matrix.mul_assoc L M,← he,
      ← Matrix.mul_assoc L,← hcomm,hk,hcomm]
  have hv : M*Uᵀ = P := by
    unfold U
    rw [transpose_mul,hl,← Matrix.mul_assoc,← he,Matrix.mul_assoc,hcomm,← Matrix.mul_assoc,hk]
  refine ⟨U,PolarTest.of_projection ?_,by rw [hv]; rfl⟩
  rw [hu,Matrix.mul_assoc L,← Matrix.mul_assoc P,hk]

theorem PolarTest.bound {U : Matrix I J ℝ} (hu : PolarTest U) (M : Matrix I J ℝ) :
    (M*Uᵀ).trace ≤ nuclear M := by
  obtain ⟨_,_,B,C,h,hb,hc⟩ := nuclear_factors M
  have hv := trace_cauchy C (Bᵀ*U)
  rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← h] at hv
  have hm : mass (Bᵀ*U) ≤ nuclear M := (hu Bᵀ).trans_eq ((mass_trans B).trans hb)
  apply le_of_sq_le_sq _ (nuclear_nn _)
  rw [sq (nuclear M)]
  exact hv.trans (mul_le_mul hc hm (mass_nn _) (nuclear_nn _))

theorem nuclear_add (M N : Matrix I J ℝ) :
    nuclear (M+N) ≤ nuclear M + nuclear N := by
  obtain ⟨U,hu,he⟩ := polar_test_exists (M+N)
  rw [← he,Matrix.add_mul,trace_add]
  exact add_le_add (hu.bound _) (hu.bound _)

theorem nuclear_smul (M : Matrix I J ℝ) (ha : 0 ≤ a) :
    nuclear (a • M) ≤ a * nuclear M := by
  obtain ⟨U,hu,he⟩ := polar_test_exists (a • M)
  rw [← he,Matrix.smul_mul,trace_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hu.bound _) ha

theorem nuclear_charge (B : Matrix I Z ℝ) (C : Matrix Z J ℝ) :
    nuclear (B*C)^2 ≤ mass B * mass C := by
  obtain ⟨U,hu,he⟩ := polar_test_exists (B*C)
  have hv := trace_cauchy C (Bᵀ*U)
  rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,trace_mul_comm,
    ← Matrix.mul_assoc,he] at hv
  rw [mul_comm]
  exact hv.trans (mul_le_mul_of_nonneg_left ((hu Bᵀ).trans_eq (mass_trans _)) (mass_nn _))

theorem nuclear_trace (P : Matrix I I ℝ) :
    P.trace ≤ nuclear P := by
  classical
  have h : PolarTest (1 : Matrix I I ℝ) := by intro Z _ A; rw [Matrix.mul_one]
  simpa only [transpose_one,Matrix.mul_one] using h.bound P

end LogRank.Angle
