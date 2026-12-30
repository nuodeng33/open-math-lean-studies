module

public import LogRank.SharpCrossSketch

/-! Project each later test to the intrinsic witness span. Selection of
the initial population and its frame is uniform in both later maps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet.SharpCross

open Finset Matrix Moment Compression Real

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y} {n a r e : ℕ} {t : ℝ}
variable {T : Finset Y} {R : Matrix H H ℝ}

private theorem good_half (hr : r ≤ n^e) (hn : 2^(8192*(e+3)) ≤ n)
    (h : Prepared ((n:ℝ)^8) A U R) (hQ : Contractive Q) (hS : Contractive S)
    {b : Y → Z → ℝ} (hb : ∀ i ∈ U, b i ⬝ᵥ b i ≤ 1)
    (hspan : listRank b ≤ r) (he : ∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i)
    (hp : ∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((n:ℝ)^6)⁻¹) :
    U.card ≤ 2*(small U A S (n:ℝ)⁻¹).card := by
  obtain ⟨D,hD,hs,hm,hf⟩ := rank_project b
  have hq := dim_compose hD hQ
  have ht : Angle.mass (D * Q) ≤ r :=
    (adv_mass_right hQ D).trans (hm.trans_le (by exact_mod_cast hspan))
  have he' (i) (hi : i ∈ U) : flat (A i * Sᵀ) = (D * Q)ᵀ *ᵥ b i := by
    rw [he i hi,transpose_mul,hs,← mulVec_mulVec,hf]
  have hp' (w : L → ℝ) (hw : w ⬝ᵥ w = 1) :
      avg U (fun i => probe (D * Q) (A i) w) ≤ ((n:ℝ)^6)⁻¹ := by
    rw [← h.frame.measured (D*Q) w]
    exact (dim_probe Q R w hD).trans (hp w hw)
  obtain ⟨t,ht',hn',k,hk,hsize,hd,hu⟩ := room hr hn
  rcases choose ht' hn' h.regular hq hS hb he' hp' with hh|⟨V,hV,⟨C⟩⟩
  · exact hh
  exact (impossible ht' hn' (positive hn) hk hsize hd hu hV hq ht C).elim

theorem crossed_contraction_rank (A : Y → Matrix H I ℝ) (hr : r ≤ n^e)
    (hn : 2^(8192*(e+3)) ≤ n) (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1)
    (hspan : listRank (fun i => flat (A i)) ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H H ℝ, U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ (n:ℝ)^8 * log ((r:ℝ) + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((n:ℝ)^6)⁻¹) →
      U.card ≤ 2 * (small U A S (n:ℝ)⁻¹).card := by
  have hn' : 1 < n := lt_of_lt_of_le (one_lt_pow₀ (by decide) (by omega)) hn
  have hK : (1:ℝ) < (n:ℝ)^8 := one_lt_pow₀ (by exact_mod_cast hn') (by decide)
  obtain ⟨U,hs,hc,h⟩ := rank_regular (b := fun i => flat (A i)) hK hT
    (fun i => (flat_mass _).trans_le (hA i)) hspan
  obtain ⟨R,hR⟩ := frame_for h.1 hA
  have hprep : Prepared ((n:ℝ)^8) A U R := ⟨hK,h,hR⟩
  refine ⟨U,hs,R,h.1,hR.budget,hc,?_⟩
  intro L K _ _ Q S hQ hS b hb he hp
  obtain ⟨c,hc,hs,he'⟩ := rank_preimage A Q S b he
  exact good_half hr hn hprep hQ hS (fun i hi => (hs i hi).trans (hb i hi))
    (hc.trans hspan) he' hp

end LogRank.Jet.SharpCross
