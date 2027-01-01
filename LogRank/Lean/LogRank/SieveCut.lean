module

public import LogRank.SieveSelect

/-! Only the synthesis maps enter the choice of the population and probe. The full matrix list may be supplied later. -/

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


open MatchScale (cutWidth cut_width_pos)

def cutScale (d a t : ℕ) : ℝ := 2 * (t:ℝ)^(d+a+15)

theorem cut_scale_pos (ht : 0 < t) : 0 < cutScale d a t := by
  unfold cutScale
  positivity

theorem cut_rank_charge (r d : ℕ) (ha : a ≤ d) (ht : 0 < t) :
    ((cutScale d a t)^2)⁻¹ + (cutWidth r d t:ℝ)⁻¹ * (r:ℝ) ≤ ((t:ℝ)^(2*d+2*a+30))⁻¹ := by
  have he : 0 < (t:ℝ)^(2*d+2*a+30) := by positivity
  have hh : 2 * ((r:ℝ)+1) * (t:ℝ)^(2*d+2*a+30) ≤ cutWidth r d t := by
    rw [MatchScale.cutWidth]
    push_cast
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast ht : 1 ≤ (t:ℝ)) (by omega)) (by positivity)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((inv_le_inv₀ (lt_of_lt_of_le (by positivity) hh) (by positivity)).mpr hh)
    (Nat.cast_nonneg r))).trans ?_
  rw [cutScale, mul_pow, ← pow_mul, show (d+a+15)*2 = 2*d+2*a+30 by omega]
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) r]

theorem crossed_contraction_cut (F : Y → Matrix H J ℝ)
    (ha : a ≤ d) (hr : r ≤ t^e)
    (hR₀ : Frost.Scale d e t) (hT : T.Nonempty) (hF : ∀ i, Angle.mass (F i) ≤ 1)
    (hfr : colRank F ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H (Fin (cutWidth r d t)) ℝ,
      U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ charge t d a * log ((listRank (fun i => flat (F i)):ℝ) + 1) ∧
      ∀ (I L K : Type) [Fintype I] [Fintype L] [Fintype K],
      ∀ A : Y → Matrix H I ℝ, listRank (fun i => flat (A i)) ≤ r →
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((cutScale d a t)^2)⁻¹) →
      U.card ≤ 2 * (safe U F A S t d a).card := by
  have hn' := hR₀.pos
  obtain ⟨U,hs,hc,h⟩ := rank_regular (b := fun i => flat (F i)) (fee_gt hR₀ a) hT
    (fun i => (flat_mass _).trans_le (hF i)) le_rfl
  obtain ⟨C,hf⟩ := frame_for h.1 hF
  obtain ⟨R,W,hg,hR,hW⟩ := cut_rank_right C (cut_width_pos r d hn') hf.budget
  refine ⟨U,hs,R,h.1,hR,hc,?_⟩
  intro I L K _ _ _ A hspan Q S hQ b hb he hp
  obtain ⟨c,hrc,hbc,hec⟩ := rank_preimage A Q S b he
  obtain ⟨D,hD,hDt,hDm,hfix⟩ := rank_project c
  have hm : Angle.mass D ≤ r := hDm.trans_le (by exact_mod_cast hrc.trans hspan)
  refine select hR₀ hr h hfr (dim_compose hD hQ) ((adv_mass_right hQ D).trans hm)
    (b := c) (fun i hi => (hbc i hi).trans (hb i hi)) ?_ ?_
  · intro i hi
    rw [hec i hi,transpose_mul,hDt,← mulVec_mulVec,hfix]
  intro w hw
  rw [← hf.measured (D*Q) w]
  apply (cut_rank_estimate (by positivity) hg hW hQ hD hw).trans
  exact (add_le_add (hp w hw) (mul_le_mul_of_nonneg_left hm (by positivity))).trans
    (cut_rank_charge r d ha hn')

end LogRank.Sieve
