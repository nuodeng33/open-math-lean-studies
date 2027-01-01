module

public import LogRank.FrostContradiction
public import LogRank.FrostWitness
public import LogRank.FrostScale

/-! From intrinsic list rank to one population valid for all
subsequent contractions at the prescribed precision. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d p t a e r : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}
variable {T : Finset Y} {R : Matrix H H ℝ}

private theorem base_room (h : Scale d e t) :
    MatchScale.Room d (e*(8*d)+2*d*(8*d)) t := by
  obtain ⟨b,hbt,hb⟩ := h
  exact raise_base hb ((power_ge hb).trans_eq hbt.symm)

private theorem good_half (hr : r ≤ t^e) (hR : Scale d e t)
    (h : Prepared ((t:ℝ)^(4*d+8)) A U R) (hQ : Contractive Q) (hS : Contractive S)
    {b : Y → Z → ℝ} (hb : ∀ i ∈ U, b i ⬝ᵥ b i ≤ 1)
    (hspan : listRank b ≤ r) (he : ∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i)
    (hp : ∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((t:ℝ)^(4*d+30))⁻¹) :
    U.card ≤ 2*(small U A S ((t^d:ℕ):ℝ)⁻¹).card := by
  obtain ⟨D,hD,hs,hm,hf⟩ := rank_project b
  have hq := dim_compose hD hQ
  have ht : Angle.mass (D * Q) ≤ r :=
    (adv_mass_right hQ D).trans (hm.trans_le (by exact_mod_cast hspan))
  have he' (i) (hi : i ∈ U) : flat (A i * Sᵀ) = (D * Q)ᵀ *ᵥ b i := by
    rw [he i hi,transpose_mul,hs,← mulVec_mulVec,hf]
  have hp' (w : L → ℝ) (hw : w ⬝ᵥ w = 1) :
      avg U (fun i => probe (D * Q) (A i) w) ≤ ((t:ℝ)^(4*d+30))⁻¹ := by
    rw [← h.frame.measured (D*Q) w]
    exact (dim_probe Q R w hD).trans (hp w hw)
  rcases Frost.choose (base_room hR) h.regular hq hS hb he' hp' with hh|⟨V,hV,⟨C⟩⟩
  · exact hh
  exact (impossible hR hr hV hq ht C).elim

theorem crossed_contraction_rank (A : Y → Matrix H I ℝ) (hr : r ≤ t^e)
    (hR : Scale d e t) (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1)
    (hspan : listRank (fun i => flat (A i)) ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H H ℝ, U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ (t:ℝ)^(4*d+8) * log ((r:ℝ) + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((t:ℝ)^(4*d+30))⁻¹) →
      U.card ≤ 2 * (small U A S ((t^d:ℕ):ℝ)⁻¹).card := by
  have hn' : 1 < t := by have := (base_room hR).large; omega
  have hK : (1:ℝ) < (t:ℝ)^(4*d+8) := one_lt_pow₀ (by exact_mod_cast hn') (by omega)
  obtain ⟨U,hs,hc,h⟩ := rank_regular (b := fun i => flat (A i)) hK hT
    (fun i => (flat_mass _).trans_le (hA i)) hspan
  obtain ⟨R,hframe⟩ := frame_for h.1 hA
  have hprep : Prepared ((t:ℝ)^(4*d+8)) A U R := ⟨hK,h,hframe⟩
  refine ⟨U,hs,R,h.1,hframe.budget,hc,?_⟩
  intro L K _ _ Q S hQ hS b hb he hp
  obtain ⟨c,hc,hs,he'⟩ := rank_preimage A Q S b he
  exact good_half hr hR hprep hQ hS (fun i hi => (hs i hi).trans (hb i hi))
    (hc.trans hspan) he' hp

end LogRank.Frost
