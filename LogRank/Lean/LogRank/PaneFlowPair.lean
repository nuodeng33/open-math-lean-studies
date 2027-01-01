module

public import LogRank.PaneFlowSlice
public import LogRank.JetProducts

/-! Restriction to a pair of coordinate bands preserves all response values. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


open Compression
namespace Band
variable [DecidableEq H] [DecidableEq L] {v : Y → H → ℝ} {w : Y → L → ℝ}
    {T : Finset Y} (A : Spectrum v T) (B : Spectrum w T) (S : Finset H) (R : Finset L)
    (Q : Matrix Z (H × L) ℝ)

def both : Matrix Z (↥S × ↥R) ℝ := Q * kronecker (incl A S) (incl B R)

theorem both_short (hQ : Contractive Q) : Contractive (both A B S R Q) := by
  apply dim_compose hQ
  intro u
  rw [test_cov,show (kronecker (incl A S) (incl B R))ᵀ =
      kronecker (incl A S)ᵀ (incl B R)ᵀ from rfl,
    Matrix.kronecker,Matrix.kronecker,← Matrix.mul_kronecker_mul,gram,gram,
    one_kronecker_one,one_mulVec]

omit [Fintype Z] in
theorem both_apply (x : ↥S → ℝ) (y : ↥R → ℝ) :
    both A B S R Q *ᵥ tens x y = Q *ᵥ tens (incl A S *ᵥ x) (incl B R *ᵥ y) := by
  rw [both,← mulVec_mulVec,kron_tens]

theorem both_mass :
    Angle.mass (both A B S R Q) =
      ∑ j : ↥R, Angle.mass (sectionAt Q ((incl B R).col j) * incl A S) := by
  rw [both,mass_after,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mass_after]
  refine sum_congr rfl fun i _ => ?_
  change test Q (tens ((incl A S).col i) ((incl B R).col j)) = _
  rw [section_test]
  rfl

theorem both_bound {t : ℝ}
    (ht : ∀ y : L → ℝ, y ⬝ᵥ y = 1 → avg T (fun i => test Q (tens (v i) y)) ≤ t)
    (j : ℕ) :
    weight A j * Angle.mass (both A B (slice A j) R Q) ≤
    (Fintype.card (↥(slice A j)) : ℝ) * Fintype.card (↥R) * t := by
  have hh (u : ↥R) : 1 / (2:ℝ)^(j+1) *
      Angle.mass (sectionAt Q ((incl B R).col u) * incl A (slice A j)) ≤ t := by
    apply (measure_lower A (slice A j) _ (fun i h => (slice_bounds A h).1)).trans
    simpa only [section_test] using ht ((incl B R).col u) (col_unit B R u)
  rw [weight,both_mass,Fintype.card_coe (slice A j),mul_assoc,mul_assoc,
    Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun u _ => hh u)

end Band

end LogRank.PaneFlow
