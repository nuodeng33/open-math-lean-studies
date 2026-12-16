import ParityHistGlue
/-! C.3 on a compact interval. Block counts and geometric constants
may use different neighborhoods, and only finitely many are needed. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Filter MeasureTheory
open scoped Topology Classical ENNReal

theorem rel_cover {J : Set ℝ} {μ : ℝ → Measure ℝ} {p : ℝ → ℝ}
    (hJ : IsCompact J)
    (hp : ∀ s ∈ J, ∃ U : Set ℝ, ∃ C : ℝ, s ∈ U ∧ IsOpen U ∧ 0 ≤ C ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, RelOn (μ r) p (C*r) U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, RelOn (μ r) p (C*r) J := by
  choose U C hmem ho hc hh using (fun x : J => hp x x.2)
  obtain ⟨A,ha⟩ := hJ.elim_finite_subcover U ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hmem _⟩)
  have hf : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i ∈ A, RelOn (μ r) p (C i*r) (U i) :=
    (eventually_all_finset A).mpr (fun i _ => hh i)
  refine ⟨∑ i ∈ A, C i, Finset.sum_nonneg fun i _ => hc i, ?_⟩
  filter_upwards [hf,self_mem_nhdsWithin] with r hr hr'
  apply RelOn.restrict _ hJ.measurableSet ha
  refine rel_union A U (fun i _ => (ho i).measurableSet) ?_
  intro i hi
  exact (hr i hi).weaken (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=C) (fun j _ => hc j) hi) (le_of_lt (show 0 < r from hr')))

variable {ι : Type} [Fintype ι] {D : Dynamics ι} {P : Guard ι}

def Windows (D : Dynamics ι) (P : Guard ι) (J : Set ℝ) :=
  ∀ s ∈ J, ∃ a b g C : ℝ, s ∈ Ioo a b ∧ 0 < g ∧ 0 ≤ C ∧
    (∀ t ∈ Icc a b, idealArea D P t = 0 ∨ g ≤ idealArea D P t) ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ T : Set ℝ, ∃ W : Patch D P T r, volume T < ∞ ∧
      window D r a b 0 ⊆ T ∧ errRad W ≤ 1/2 ∧ errorConst W ≤ C

theorem C3 {J : Set ℝ} (hJ : IsCompact J) (hw : Windows D P J)
    {f : ℝ → ℕ → Base → ℝ} {l : ℝ → Base → ℝ}
    (ht : ∀ᶠ r : ℝ in 𝓝[>] 0, agrees D P r (f r) ∧ (∀ n, Measurable (f r n)) ∧
      Measurable (l r) ∧
      ∀ x ∈ forever D P r, Tendsto (fun n => f r n x) atTop (𝓝 (l r x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      RelOn (projected (l r) (forever D P r)) (idealArea D P) (C*r) J := by
  apply rel_cover hJ
  intro s hs
  obtain ⟨a,b,g,C,hs',hg,hc,hgap,hU⟩ := hw s hs
  refine ⟨Ioo a b,C/g,hs',isOpen_Ioo,div_nonneg hc hg.le,?_⟩
  filter_upwards [ht,hU] with r ht' hu
  obtain ⟨T,W,hT,hs',he,hC⟩ := hu
  have hW : RelOn (projected (l r) (forever D P r)) (idealArea D P)
      (errorConst W/g*r) (Ioo a b) :=
    density_piece W he hs' hT ht'.1 ht'.2.1 ht'.2.2.1 ht'.2.2.2
      hg hgap measurableSet_Ioo Ioo_subset_Icc_self
  exact hW.weaken (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC hg.le) W.room.1.1)

#print axioms rel_cover
#print axioms C3

end MAIS.CoinLine.Parity.History

