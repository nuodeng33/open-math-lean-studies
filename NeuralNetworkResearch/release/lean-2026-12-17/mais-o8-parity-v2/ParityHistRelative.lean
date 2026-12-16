import ParityHistWeak
/-! Relative C.3 on a closed terminal subinterval. The density is produced
for each r, including at the zero-area edge. No joint measurable choice
in r is used. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory Filter
open scoped ENNReal NNReal Classical
variable [Fintype ι] {P : Guard ι} {T U : Set ℝ}

open scoped Topology
variable {a b : ℝ} {f : ℕ → Base → ℝ} {l : Base → ℝ} {v : Base}

open MAIS.CoinLine.ParityChart

theorem density_window (W : Patch D P T r) (h : errRad W ≤ 1/2)
    (hs : window D r a b 0 ⊆ T) (hT : volume T < ∞)
    (hf : agrees D P r f) (hm : ∀ n, Measurable (f n)) (hl : Measurable l)
    (ht : ∀ x ∈ forever D P r, Tendsto (fun n => f n x) atTop (𝓝 (l x)))
    {g : ℝ} (hg : 0 < g) (hgap : ∀ s ∈ Set.Icc a b, idealArea D P s = 0 ∨ g ≤ idealArea D P s) :
    ∃ q : ℝ → ℝ, Measurable q ∧
      projected l (forever D P r ∩ l ⁻¹' Set.Icc a b) =
        ParityChart.density (volume.restrict T) q ∧
      ∀ᵐ s ∂volume.restrict T, 0 ≤ (Set.Icc a b).indicator (idealArea D P) s ∧
        0 ≤ q s ∧ |q s-(Set.Icc a b).indicator (idealArea D P) s| ≤
          (errorConst W*r/g)*(Set.Icc a b).indicator (idealArea D P) s := by
  haveI : IsFiniteMeasure (volume.restrict T) := ⟨by rw [Measure.restrict_apply_univ];exact hT⟩
  obtain ⟨ha,ha'⟩ := actual_weak W hs hf hm hl ht
  obtain ⟨hi,hi'⟩ := ideal_weak W hs
  have hs' (n : ℕ) := (window_mono D W.room.1.1 a b (Nat.zero_le n)).trans hs
  refine relative_density_from_histories ((idealArea_m W.borel).indicator measurableSet_Icc)
    (mul_nonneg (error_nn W) W.room.1.1) hg W.hg W.hg' ?_ ha hi ?_ ?_
  · filter_upwards with s
    by_cases hu : s ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hu]; exact hgap s hu
    · exact Or.inl (Set.indicator_of_notMem hu _)
  · exact Eventually.of_forall fun n => compare_test W h measurableSet_Icc
      (hs' n) (hm n) (follows_of_agrees hf)
  · intro J
    refine ⟨rareFactor W J,?_⟩
    filter_upwards [eventually_ge_atTop J] with n hn
    exact rare_test W h measurableSet_Icc (hs' n)
      (window_mono D W.room.1.1 a b (Nat.sub_le n J)) (hm n) (follows_of_agrees hf) J hn

theorem density_piece (W : Patch D P T r) (h : errRad W ≤ 1/2)
    (hs : window D r a b 0 ⊆ T) (hT : volume T < ∞)
    (hf : agrees D P r f) (hm : ∀ n, Measurable (f n)) (hl : Measurable l)
    (ht : ∀ x ∈ forever D P r, Tendsto (fun n => f n x) atTop (𝓝 (l x)))
    {g : ℝ} (hg : 0 < g) (hgap : ∀ s ∈ Set.Icc a b, idealArea D P s = 0 ∨ g ≤ idealArea D P s)
    (hu : MeasurableSet U) (sub : U ⊆ Set.Icc a b) :
    ∃ q : ℝ → ℝ, Measurable q ∧
      (projected l (forever D P r)).restrict U =
        ParityChart.density (volume.restrict U) q ∧
      ∀ᵐ s ∂volume.restrict U, 0 ≤ idealArea D P s ∧
        0 ≤ q s ∧ |q s-idealArea D P s| ≤ (errorConst W/g)*r*idealArea D P s := by
  obtain ⟨q,hq,he,hr⟩ := density_window W h hs hT hf hm hl ht hg hgap
  have hU := sub.trans ((window_zero D W.room.1.1 a b 0).trans hs)
  refine ⟨q,hq,?_,?_⟩
  · rw [projected_cut _ hl measurableSet_Icc] at he
    rw [←Measure.restrict_restrict_of_subset sub,he,ParityChart.density,
      restrict_withDensity hu,Measure.restrict_restrict_of_subset hU]
    rfl
  · filter_upwards [ae_restrict_mem hu,ae_mono (Measure.restrict_mono hU le_rfl) hr]
      with s hx hsx
    rw [Set.indicator_of_mem (sub hx)] at hsx
    rwa [show errorConst W*r/g = (errorConst W/g)*r by ring] at hsx

#print axioms density_piece

end MAIS.CoinLine.Parity.History

