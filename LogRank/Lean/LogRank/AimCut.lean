module

public import LogRank.AimRank

/-! Truncate the probe with the original width and the smaller prescribed-direction scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Aim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d e r t : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}
variable {T : Finset Y}

open MatchScale (cutWidth cut_width_pos)

def cutScale (d t : ℕ) : ℝ := 2 * (t:ℝ)^(d+15)

theorem cut_scale_pos (ht : 0 < t) : 0 < cutScale d t := by
  unfold cutScale
  positivity

theorem cut_rank_charge (r d : ℕ) (ht : 0 < t) :
    ((cutScale d t)^2)⁻¹ + (cutWidth r d t:ℝ)⁻¹ * (r:ℝ) ≤ ((t:ℝ)^(2*d+30))⁻¹ := by
  have he : 0 < (t:ℝ)^(2*d+30) := by positivity
  have hh : 2 * ((r:ℝ)+1) * (t:ℝ)^(2*d+30) ≤ cutWidth r d t := by
    rw [MatchScale.cutWidth]
    push_cast
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast ht : 1 ≤ (t:ℝ)) (by omega)) (by positivity)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((inv_le_inv₀ (lt_of_lt_of_le (by positivity) hh) (by positivity)).mpr hh)
    (Nat.cast_nonneg r))).trans ?_
  rw [cutScale, mul_pow, ← pow_mul, show (d+15)*2 = 2*d+30 by omega]
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) r]

theorem crossed_contraction_cut (A : Y → Matrix H I ℝ) (v : Y → H → ℝ) (hr : r ≤ t^e)
    (hR₀ : Frost.Scale d e t) (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1)
    (hspan : listRank (fun i => flat (A i)) ≤ r)
    (hv : ∀ i, v i ⬝ᵥ v i = 1) (hvr : listRank v ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H (Fin (cutWidth r d t)) ℝ,
      U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ (t:ℝ)^(4*d+16) * log ((r:ℝ) + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((cutScale d t)^2)⁻¹) →
      U.card ≤ 2 * (small U A v S ((t^d:ℕ):ℝ)⁻¹).card := by
  have hn' := hR₀.pos
  obtain ⟨U,hs,C,hu,hC,hc,hcross⟩ := crossed_contraction_rank A v hr hR₀ hT hA hspan hv hvr
  obtain ⟨R,W,hg,hR,hW⟩ := cut_rank_right C (cut_width_pos r d hn') hC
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
    (cut_rank_charge r d hn')

end LogRank.Aim
