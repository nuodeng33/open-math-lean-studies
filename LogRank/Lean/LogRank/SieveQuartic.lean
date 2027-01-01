module

public import LogRank.SieveBoundary

/-! The old quartic exponent is forced at reciprocal-square rank even for a single label, regardless of the probe width. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



variable {n : ℕ} {τ W : ℝ}

theorem fourth_power {A : Matrix H I ℝ} {b : Z → ℝ}
    (hS : Contractive S) (hb : b ⬝ᵥ b ≤ 1) (he : flat (A * Sᵀ) = Qᵀ *ᵥ b)
    {w : L → ℝ} (hw : w ⬝ᵥ w = 1) :
    test (A*Sᵀ) w ^ 2 ≤ probe Q A w := by
  let D := sectionAt Q w
  have ha := test_mass (D*A) ((hS.trans w).trans_eq hw)
  rw [test, mulVec_mulVec, Matrix.mul_assoc] at ha
  have hc := (LogRank.Angle.cs b ((D * (A*Sᵀ)) *ᵥ w)).trans
    (mul_le_of_le_one_left (LogRank.Angle.nn _) hb)
  rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose] at hc
  have h₁ : Dᵀ *ᵥ b = (A*Sᵀ) *ᵥ w := (identity_test he w).symm
  rw [h₁,mulVec_mulVec] at hc
  rw [probe_mass]
  exact hc.trans ha

theorem fourth_suffices (n : ℕ) (ht : 0 < τ) (hp : 0 < W)
    (h : 1 ≤ W * τ^4) : Single n τ W := by
  intro H I _ _ A _ hA
  refine ⟨I,inferInstance,A,hA,?_⟩
  intro L K _ _ Q S b _ hS hb he hq
  by_contra hh
  let p := principalOf hh
  have hv := (fourth_power hS hb he p.unit).trans (hq p.w p.unit)
  rw [test_cov,p.eigen,dotProduct_smul,smul_eq_mul,p.unit,mul_one,← pow_mul] at hv
  have hi : W⁻¹ ≤ τ^4 := by rwa [inv_le_iff_one_le_mul₀ hp,mul_comm]
  exact (pow_lt_pow_left₀ p.large ht.le (by decide : 4 ≠ 0)).not_ge (hv.trans hi)

/-- Every positive label-rank budget contains the extremal one-label instance. -/
theorem quartic_iff {m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    (ht : 0 < τ) (hu : (n:ℝ) * τ^2 = 1) (hp : 0 < W) :
    Single m τ W ↔ 1 ≤ W * τ^4 := by
  refine ⟨fun h => ?_,fourth_suffices m ht hp⟩
  have hx := (single_capacity_iff hn ht hu hp).mp
    (fun H I _ _ A ha => h H I A (ha.trans hm))
  have hh := mul_le_mul_of_nonneg_right hx (sq_nonneg τ)
  rwa [hu,mul_assoc,← pow_add] at hh

end LogRank.Sieve
