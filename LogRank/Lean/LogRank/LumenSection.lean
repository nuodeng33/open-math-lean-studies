module

public import LogRank.LumenProbe
public import LogRank.LumenNumbers

/-! Rectangular tests yield pairwise splits from a single regularized section. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lumen

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression

variable {d t q : ℕ}

variable {H L I Z Y J : Type} [Fintype J] [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}

theorem stack_mass (G : Matrix J H ℝ) (M : Matrix H I ℝ) :
    test (stack G I) (flat M) = Angle.mass (G * M) := by
  rw [stack_test, mass_after]
  rfl

theorem principal_bound {M : Matrix H I ℝ} {τ : ℝ}
    (P : Principal (M * Sᵀ) τ) (ht : 0 < τ) (hs : Contractive Sᵀ)
    (G : Matrix J H ℝ) :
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

theorem section_split (hR : MatchScale.Room d 0 t) {G : Matrix H H ℝ}
    {w : L → ℝ} (hG : Shrink (sectionAt Q w)ᵀ (strength d t q ^ 2) G)
    {M : Matrix H I ℝ} (P : Principal (M * Sᵀ) ((t^d:ℕ):ℝ)⁻¹)
    (hs : Contractive Sᵀ)
    (hh : (t:ℝ)^(4*d+8*q+4) *
      test (stack (cascade (strength d t q) (sectionAt Q w) G) I) (flat M) ≤
        (t:ℝ)^(2*d+4*q+4)) :
    Split Q d t q P.v w := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast hR.pos
  have hp : 0 < ((t^d:ℕ):ℝ)⁻¹ := by rw [Nat.cast_pow]; positivity
  have hv : en P.v = 1 := P.unit_v hp
  let T := cascade (strength d t q) (sectionAt Q w) G
  have hb : test T P.v ≤ 1/(t:ℝ)^(4*q) := by
    have hu := (mul_le_mul_of_nonneg_left (principal_bound P hp hs T)
        (by positivity : 0 ≤ (t:ℝ)^(4*d+8*q+4))).trans hh
    have he : (t:ℝ)^(4*d+8*q+4) * (((t^d:ℕ):ℝ)⁻¹)^2 =
        (t:ℝ)^(2*d+4*q+4) * (t:ℝ)^(4*q) := by
      rw [Nat.cast_pow, inv_pow, ← pow_mul, ← div_eq_mul_inv,
        div_eq_iff (by positivity), ← pow_add, ← pow_add]
      congr 1
      omega
    rw [← mul_assoc, he, mul_assoc] at hu
    have hm : (t:ℝ)^(4*q) * test T P.v ≤ 1 :=
      le_of_mul_le_mul_left (hu.trans_eq (mul_one _).symm) (by positivity)
    exact (le_div_iff₀' (by positivity)).mpr hm
  have he := mul_le_mul_of_nonneg_left hb hG.pos.le
  unfold T at he
  rw [cascade_test (strength_pos hR q)] at he
  refine ⟨P.v - G *ᵥ P.v, G *ᵥ P.v, (sub_add_cancel _ _).symm,
    (hG.drop P.v).trans_eq hv, ?_, ?_⟩
  · exact le_of_mul_le_mul_left ((le_add_of_nonneg_left (en_nn _)).trans he) hG.pos
  · change test Q (tens (P.v - G *ᵥ P.v) w) ≤ _
    rw [section_test]
    apply le_trans (le_add_of_nonneg_right (mul_nonneg hG.pos.le (en_nn (G *ᵥ P.v))))
    apply le_trans he
    rw [strength_sq,div_mul_eq_mul_div,mul_one_div,div_self (by positivity)]

end LogRank.Lumen
