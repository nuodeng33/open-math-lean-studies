module

public import LogRank.CrossProbe

/-! The right singular vector supplies a normalized linear combination of column probes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z]
  {A : Y → Matrix H I ℝ} {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {t : ℝ}


open Angle

theorem test_mass (D : Matrix Z I ℝ) {v : I → ℝ} (hv : v ⬝ᵥ v ≤ 1) :
    test D v ≤ mass D := by
  rw [test,dotProduct,mass_sum]
  apply sum_le_sum
  intro i _
  rw [← sq]
  change (D i ⬝ᵥ v)^2 ≤ _
  apply (cs (D i) v).trans
  simpa only [dotProduct,sq] using mul_le_of_le_one_right (nn (D i)) hv

variable {M : Matrix H I ℝ}

theorem Principal.gain (P : Principal (M*Sᵀ) t) (ht : 0 < t)
    (hs : Contractive Sᵀ) (Q : Matrix Z (H × L) ℝ) (w : L → ℝ) :
    t^2 * test Q (tens P.v w) ≤ probe Q M w := by
  have he : (Sᵀ *ᵥ P.w) ⬝ᵥ (Sᵀ *ᵥ P.w) ≤ 1 := (hs _).trans_eq P.unit
  have hx := test_mass (sectionAt Q w * M) he
  rw [section_test,probe_mass]
  have hl : 0 < P.level := ht.trans P.large
  have hu : t^2 * (P.level⁻¹)^2 ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos hl),one_mul]
    exact pow_le_pow_left₀ ht.le P.large.le 2
  rw [v,test_mul,← mul_assoc]
  apply le_trans (mul_le_of_le_one_left (test_nonneg _ _) hu)
  rw [← mulVec_mulVec]
  simpa only [test,mulVec_mulVec,Matrix.mul_assoc] using hx

theorem Regular.probe_controlled
    (h : Regular K (fun i => flat (A i)) U) (hk : 0 < K)
    (hQ : Contractive Q) {w : L → ℝ} (hw : w ⬝ᵥ w = 1) :
    Controlled K U (fun i => probe Q (A i) w) := by
  simpa only [test_probe] using h.controlled hk ((hQ.sectionAt hw).stack I)

theorem pair_large {M : Matrix H I ℝ}
    (P : Principal (M*Sᵀ) t) (ht : 0 < t) (hK : 0 < K)
    (hs : Contractive Sᵀ) (Q : Matrix Z (H × L) ℝ) (w : L → ℝ) (s : ℝ)
    (he : 2*(s+2)/(K*t^2) < test Q (tens P.v w)) :
    2*(s+2) < K * probe Q M w := by
  have hh := (div_lt_iff₀ (mul_pos hK (sq_pos_of_pos ht))).mp he
  rw [mul_comm (test _ _),mul_assoc] at hh
  exact hh.trans_le (mul_le_mul_of_nonneg_left (P.gain ht hs Q w) hK.le)

end LogRank.Moment
