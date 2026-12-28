module

public import LogRank.CutRankProbe

/-! A list of size controlled by the input span rank suffices for every
subsequent pair of contractions. The output estimate tests the full samples. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Matrix Moment Finset Real
variable {Y H I : Type} [Fintype H] [Fintype I] {n r : ℕ} {T : Finset Y}

theorem crossed_contraction_cut (A : Y → Matrix H I ℝ) (hd : RankRoom r n)
    (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1)
    (hr : listRank (fun i => flat (A i)) ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H (Fin (cutWidth r n)) ℝ,
      U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ (n:ℝ)^64 * log ((r:ℝ) + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((cutScale n)^2)⁻¹) →
      U.card ≤ 2 * (small U A S (n:ℝ)⁻¹).card := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) hd.1
  obtain ⟨U,hs,C,hu,hC,hc,hcross⟩ := crossed_contraction_rank A hd hT hA hr
  obtain ⟨R,W,hg,hR,hW⟩ := cut_rank_right C (cut_width_pos r hn) hC
  refine ⟨U,hs,R,hu,hR,hc,?_⟩
  intro L K _ _ Q S hQ hS b hb he hp
  obtain ⟨c,hrc,hbc,hec⟩ := rank_preimage A Q S b he
  obtain ⟨D,hD,hDt,hDm,hfix⟩ := rank_project c
  have hm : Angle.mass D ≤ r := hDm.trans_le (by exact_mod_cast hrc.trans hr)
  refine hcross L K (D*Q) S (dim_compose hD hQ) hS c (fun i hi => (hbc i hi).trans
    (hb i hi)) ?_ (fun w hw => cut_rank_bound hn hg hW hQ hD hm hw (hp w hw))
  intro i hi
  rw [hec i hi,transpose_mul,hDt,← mulVec_mulVec,hfix]

theorem cut_rank_list (A : Y → Matrix H I ℝ) (hd : RankRoom r n)
    (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1)
    (hr : listRank (fun i => flat (A i)) ≤ r) :
    ∃ R : Matrix H (Fin (cutWidth r n)) ℝ, Angle.mass R ≤ 1 ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → K → ℝ, (∀ i, b i ⬝ᵥ b i ≤ 1) →
      (∀ i, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((cutScale n)^2)⁻¹) →
      ∃ V ⊆ T, V.Nonempty ∧
        log ((T.card:ℝ) / V.card) ≤ 1 + (n:ℝ)^64 * log ((r:ℝ) + 1) ∧
        ∀ i ∈ V, opLE (A i * Sᵀ) (n:ℝ)⁻¹ := by
  classical
  obtain ⟨U,hs,R,hu,hR,hc,hcross⟩ := crossed_contraction_cut A hd hT hA hr
  refine ⟨R,hR,?_⟩
  intro L K _ _ Q S hQ hS b hb he hp
  let V := small U A S (n:ℝ)⁻¹
  have hh : U.card ≤ 2 * V.card :=
    hcross L K Q S hQ hS b (fun i _ => hb i) (fun i _ => he i) hp
  have hv : V.Nonempty := card_pos.mp (by have := hu.card_pos; omega)
  have hvu : V ⊆ U := fun _ hi => (mem_filter.mp hi).1
  exact ⟨V,hvu.trans hs,hv,adv_log_half hT hu hv hh hc,fun _ hi => (mem_filter.mp hi).2⟩

end LogRank.Jet
