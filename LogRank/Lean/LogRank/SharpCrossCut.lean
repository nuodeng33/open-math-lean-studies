module

public import LogRank.SharpCrossRank

/-! Truncate the probe to a common number of columns. The price for
the discarded covariance is evaluated on the reduced output span. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet.SharpCross

open Finset Matrix Moment Compression Real

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y} {n a r e : ℕ} {t : ℝ}
variable {T : Finset Y}

def cutWidth (r n : ℕ) := 2 * (r+1) * n^6
def cutScale (n : ℕ) : ℝ := 2 * (n:ℝ)^3

theorem cut_width_pos (r : ℕ) (hn : 0 < n) : 0 < cutWidth r n := by
  unfold cutWidth
  positivity

theorem cut_scale_pos (hn : 0 < n) : 0 < cutScale n := by
  unfold cutScale
  positivity

theorem cut_rank_charge (r : ℕ) (hn : 0 < n) :
    ((cutScale n)^2)⁻¹ + (cutWidth r n:ℝ)⁻¹ * (r:ℝ) ≤ ((n:ℝ)^6)⁻¹ := by
  have hp : 0 < (n:ℝ)^6 := by positivity
  rw [cutScale,mul_pow,← pow_mul,show (3:ℕ)*2 = 6 by norm_num,cutWidth]
  push_cast
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) r]

theorem crossed_contraction_cut (A : Y → Matrix H I ℝ) (hr : r ≤ n^e)
    (hn : 2^(8192*(e+3)) ≤ n) (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1)
    (hspan : listRank (fun i => flat (A i)) ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H (Fin (cutWidth r n)) ℝ,
      U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ (n:ℝ)^8 * log ((r:ℝ) + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((cutScale n)^2)⁻¹) →
      U.card ≤ 2 * (small U A S (n:ℝ)⁻¹).card := by
  have hn' := positive hn
  obtain ⟨U,hs,C,hu,hC,hc,hcross⟩ := crossed_contraction_rank A hr hn hT hA hspan
  obtain ⟨R,W,hg,hR,hW⟩ := cut_rank_right C (cut_width_pos r hn') hC
  refine ⟨U,hs,R,hu,hR,hc,?_⟩
  intro L K _ _ Q S hQ hS b hb he hp
  obtain ⟨c,hrc,hbc,hec⟩ := rank_preimage A Q S b he
  obtain ⟨D,hD,hDt,hDm,hfix⟩ := rank_project c
  have hm : Angle.mass D ≤ r := hDm.trans_le (by exact_mod_cast hrc.trans hspan)
  refine hcross L K (D*Q) S (dim_compose hD hQ) hS c (fun i hi => (hbc i hi).trans
    (hb i hi)) ?_ ?_
  · intro i hi
    rw [hec i hi,transpose_mul,hDt,← mulVec_mulVec,hfix]
  intro w hw
  apply (cut_rank_estimate (by positivity) hg hW hQ hD hw).trans
  exact (add_le_add (hp w hw) (mul_le_mul_of_nonneg_left hm (by positivity))).trans
    (cut_rank_charge r hn')

end LogRank.Jet.SharpCross
