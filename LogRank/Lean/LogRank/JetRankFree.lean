module

public import LogRank.JetRankPreimage

/-! Intrinsic crossed contraction with arbitrary later dimensions and arbitrary later representing vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

open Real
variable {Y H I : Type} [Fintype H] [Fintype I] {T : Finset Y} {n r : ℕ}

theorem crossed_contraction_rank (A : Y → Matrix H I ℝ) (hd : RankRoom r n)
    (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1)
    (hr : listRank (fun i => flat (A i)) ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H H ℝ, U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ (n:ℝ)^64 * log ((r:ℝ) + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((n:ℝ)^64)⁻¹) →
      U.card ≤ 2 * (small U A S (n:ℝ)⁻¹).card := by
  have hn := hd.1
  have hK : (1:ℝ) < (n:ℝ)^64 :=
    one_lt_pow₀ (by exact_mod_cast (by omega : 1 < n)) (by decide)
  obtain ⟨U,hs,hc,h⟩ := rank_regular (b := fun i => flat (A i)) hK hT
    (fun i => (flat_mass _).trans_le (hA i)) hr
  obtain ⟨R,hR⟩ := frame_for h.1 hA
  have hprep : Prepared ((n:ℝ)^64) A U R := ⟨hK,h,hR⟩
  refine ⟨U,hs,R,h.1,hR.budget,hc,?_⟩
  intro L K _ _ Q S hQ hS b hb he hp
  obtain ⟨c,hc,hs,he'⟩ := rank_preimage A Q S b he
  exact rank_good_half hd hprep hQ hS (fun i hi => (hs i hi).trans (hb i hi))
    (hc.trans hr) he' hp

end LogRank.Jet
