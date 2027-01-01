module

public import LogRank.FrostWitnessBase

/-! A regularized section controls the retained part of a principal direction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t e : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}

theorem stack_mass (G : Matrix H H ℝ) (M : Matrix H I ℝ) :
    test (stack G I) (flat M) = Angle.mass (G * M) := by
  rw [stack_test, mass_after]
  rfl

theorem principal_bound {M : Matrix H I ℝ} {τ : ℝ}
    (P : Principal (M * Sᵀ) τ) (ht : 0 < τ) (hs : Contractive Sᵀ)
    (G : Matrix H H ℝ) :
    τ^2 * test G P.v ≤ test (stack G I) (flat M) := by
  have he : (Sᵀ *ᵥ P.w) ⬝ᵥ (Sᵀ *ᵥ P.w) ≤ 1 := (hs _).trans_eq P.unit
  have hx := test_mass (G * M) he
  have hl : 0 < P.level := ht.trans P.large
  have hu : τ^2 * (P.level⁻¹)^2 ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hl), one_mul]
    exact pow_le_pow_left₀ ht.le P.large.le 2
  rw [stack_mass, Principal.v, test_mul, ← mul_assoc]
  apply le_trans (mul_le_of_le_one_left (test_nonneg _ _) hu)
  simpa only [test, mulVec_mulVec, Matrix.mul_assoc] using hx

theorem section_scale (hR : MatchScale.Room d e t) {G : Matrix H H ℝ}
    {w : L → ℝ} (hG : Shrink (sectionAt Q w)ᵀ (1/(t:ℝ)^(2*d+12)) G)
    (M : Matrix H I ℝ) :
    (t:ℝ)^(4*d+8) * test (stack G I) (flat M) ≤
      (t:ℝ)^(6*d+32) * probe Q M w := by
  have ht := hR.real
  have ht₀ : 0 < (t:ℝ) := by linarith only [ht]
  have hh := hG.left_mass Mᵀ
  rw [← Angle.mass_trans (Mᵀ * G), ← Angle.mass_trans (Mᵀ * (sectionAt Q w)ᵀ),
    transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    hG.symmetric] at hh
  rw [stack_mass, probe_mass]
  calc
    _ = (t:ℝ)^(6*d+20) * (1/(t:ℝ)^(2*d+12) * Angle.mass (G * M)) := by
      rw [← mul_assoc, mul_one_div, show 6*d+20 = 4*d+8+(2*d+12) by omega,
        pow_add (t:ℝ) (4*d+8) (2*d+12), mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ (t:ℝ)^(6*d+20) * Angle.mass (sectionAt Q w * M) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith only [ht]) (by omega)) (Angle.mass_nn _)

theorem section_split (hR : MatchScale.Room d e t) {G : Matrix H H ℝ}
    {w : L → ℝ} (hG : Shrink (sectionAt Q w)ᵀ (1/(t:ℝ)^(2*d+12)) G)
    {M : Matrix H I ℝ} (P : Principal (M * Sᵀ) ((t^d:ℕ):ℝ)⁻¹)
    (hs : Contractive Sᵀ)
    (hh : (t:ℝ)^(4*d+8) * test (stack G I) (flat M) ≤ (t:ℝ)^(2*d+4)) :
    Split Q d t P.v w := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast hR.pos
  have hp : 0 < ((t^d:ℕ):ℝ)⁻¹ := by rw [Nat.cast_pow]; positivity
  have hv : en P.v = 1 := P.unit_v hp
  refine ⟨P.v - G *ᵥ P.v, G *ᵥ P.v, (sub_add_cancel _ _).symm,
    (hG.drop P.v).trans_eq hv, ?_, ?_⟩
  · have hu := (mul_le_mul_of_nonneg_left (principal_bound P hp hs G)
        (by positivity : 0 ≤ (t:ℝ)^(4*d+8))).trans hh
    have he : (t:ℝ)^(4*d+8) * (((t^d:ℕ):ℝ)⁻¹)^2 = (t:ℝ)^(2*d+4) * (t:ℝ)^4 := by
      rw [Nat.cast_pow, inv_pow, ← pow_mul, ← div_eq_mul_inv,
        div_eq_iff (by positivity), ← pow_add, ← pow_add]
      congr 1
      omega
    rw [← mul_assoc, he, mul_assoc] at hu
    have hm : (t:ℝ)^4 * test G P.v ≤ 1 :=
      le_of_mul_le_mul_left (hu.trans_eq (mul_one _).symm) (by positivity)
    exact (le_div_iff₀' (by positivity)).mpr hm
  · have hm := hG.minimal P.v P.v
    rw [sub_self, mulVec_zero, show en (0 : Z → ℝ) = 0 from zero_dotProduct _,
      zero_add, hv, mul_one, transpose_transpose] at hm
    change test Q (tens (P.v - G *ᵥ P.v) w) ≤ _
    rw [section_test]
    exact (le_add_of_nonneg_right (mul_nonneg hG.pos.le (en_nn _))).trans hm

end LogRank.Frost
