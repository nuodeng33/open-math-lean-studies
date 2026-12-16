import ParityDual

/-! Uniform local cone control for trajectories with the same current
    training mask, including all possible choices on limiting ties. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Chamber Finset Filter
open scoped Topology NNReal

theorem sup_state (S : State) : ‖S‖ = max |a S| ‖u S‖ := by
  have h : ‖S‖ = ‖S 0‖ := by
    apply le_antisymm _ (norm_le_pi_norm S 0)
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [Subsingleton.elim i 0]
  rw [h,Prod.norm_def,Real.norm_eq_abs]

theorem a_le (X : State) : |a X| ≤ ‖X‖ := by rw [sup_state];exact le_max_left _ _
theorem u_le (X : State) : ‖u X‖ ≤ ‖X‖ := by rw [sup_state];exact le_max_right _ _

def Preserves (V W : State) :=
  |a V| ≤ ‖u V‖ → |a W| ≤ ‖u W‖ ∧ ‖u V‖ ≤ 2*‖u W‖

theorem cone_est {η : ℝ} {M : Finset Site} {S : State}
    (h : a S = 0) (hm : Frozen.Admits M (u S)) (he : 0 < η) (he' : η ≤ ηA)
    (hq : |limitQ η (u S)-1| ≤ 1/8) {V W : State}
    (hw : ‖W-Frozen.D η M S V‖ ≤ 1/8 * ‖V‖) : Preserves V W := by
  intro hv
  have ha := Frozen.scalar_bound M h hm he he' hq V hv
  have hh := Frozen.hidden_bound M h hm he he' V hv
  rw [sup_state V,max_eq_right hv] at hw
  have ha' : |a W - a (Frozen.D η M S V)| ≤ 1/8 * ‖u V‖ :=
    (a_le _).trans hw
  have hu' : ‖u W-u (Frozen.D η M S V)‖ ≤ 1/8 * ‖u V‖ :=
    (u_le _).trans hw
  have h1 : |a W| ≤ 3/8 * ‖u V‖ := by
    have hsum := abs_add_le (a W-a (Frozen.D η M S V)) (a (Frozen.D η M S V))
    rw [sub_add_cancel] at hsum
    linarith
  have h2 : 3/4*‖u V‖ ≤ ‖u W‖ := by
    have hsum := norm_sub_le_norm_sub_add_norm_sub (u W) (u (Frozen.D η M S V)) (u V)
    have hdiff := norm_sub_le (u W) (u W-u V)
    rw [sub_sub_cancel] at hdiff
    linarith
  constructor <;> linarith [norm_nonneg (u V)]

theorem cone_all {η : ℝ} {S : State} (he : 0 < η) (he' : η ≤ ηA)
    (h : a S = 0) (hq : |limitQ η (u S)-1| ≤ 1/8) :
    ∃ B ∈ 𝓝 S, ∀ X ∈ B, ∀ Y ∈ B, live L (u X) = live L (u Y) →
      Preserves (X-Y) (update L eps η X-update L eps η Y) := by
  have h0 (M : Finset Site) :
      ∃ A ∈ 𝓝 S, ∀ X ∈ A, ∀ Y ∈ A,
        ‖Frozen.F η M X - Frozen.F η M Y - Frozen.D η M S (X-Y)‖ ≤ 1/8 * ‖X-Y‖ := by
    have hd : HasStrictFDerivAt (Frozen.F η M) (Frozen.D η M S) S :=
      (Smooth.batch_analytic (margin_analytic x label (Frozen.K M))
        (action x label (weight eps) η (Frozen.K M)) S (Set.mem_univ _)).hasStrictFDerivAt
    obtain ⟨A,hA,hf⟩ := hd.approximates_deriv_on_nhds (c := ⟨1/8,by norm_num⟩)
      (Or.inr (show (0:ℝ)<1/8 by norm_num))
    exact ⟨A,hA,hf⟩
  choose A hA hf using h0
  have hn : ∀ᶠ X in 𝓝 S, Near (u S) (u X) :=
    ((show Continuous u by unfold u;fun_prop).tendsto S).eventually (near_nhds _)
  let B := {X : State | Near (u S) (u X)} ∩ ⋂ M, A M
  have hb : B ∈ 𝓝 S := inter_mem hn (Filter.iInter_mem.mpr hA)
  refine ⟨B,hb,?_⟩
  intro X hx Y hy hm
  let M := live L (u X)
  have hd : Frozen.Admits M (u S) := by
    intro i
    unfold M
    simp only [mem_live]
    exact (hx.1 : Near (u S) (u X)) i |>.2
  rw [frozen_step η X M rfl,frozen_step η Y M hm.symm]
  exact cone_est h hd he he' hq (hf M X (Set.mem_iInter.mp hx.2 M) Y (Set.mem_iInter.mp hy.2 M))

end MAIS.CoinLine.Parity
