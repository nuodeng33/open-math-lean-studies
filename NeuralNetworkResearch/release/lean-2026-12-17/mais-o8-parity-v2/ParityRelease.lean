import ParityPaper
/-! The area lemma (C.3), stated directly at the physical parameters.
There is one positive gap on the whole interval, not a minimum over
sampled points. Density comparison is relative even at p(s)=0. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
open MAIS.CoinLine.ParityGaussian
open scoped Classical
attribute [local irreducible] pattern live
set_option maxRecDepth 4096

private theorem compact_gap {ι : Type} [Fintype ι] {D : Dynamics ι} {P : Guard ι}
    {T : Set ℝ} (hc : IsCompact T) (hw : Windows D P T) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ T, idealArea D P s = 0 ∨ c ≤ idealArea D P s := by
  choose a b g C hs hg hc0 hgap hrad using (fun x : T => hw x x.2)
  obtain ⟨F,hF⟩ := hc.elim_finite_subcover (fun i => Ioo (a i) (b i)) (fun _ => isOpen_Ioo)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hs _⟩)
  have hm (I : Finset T) : ∃ c : ℝ, 0<c ∧ ∀ i ∈ I, c ≤ g i := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one, by simp⟩
    | @insert i I _ ih =>
      obtain ⟨c,hc',hmin⟩ := ih
      refine ⟨min c (g i),lt_min hc' (hg i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact min_le_right ..
      · exact (min_le_left ..).trans (hmin j h)
  obtain ⟨c,hc',hmin⟩ := hm F
  refine ⟨c,hc',fun s h => ?_⟩
  obtain ⟨i,h⟩ := mem_iUnion.mp (hF h)
  obtain ⟨hi,hs⟩ := mem_iUnion.mp h
  exact (hgap i s (Ioo_subset_Icc_self hs)).imp_right (fun hg' => (hmin i hi).trans hg')

theorem C3_area :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η →
      ∃ b : OrthonormalBasis (Fin 3) ℝ E3, ∃ D : Dynamics (OpenMasks b),
      ActualGuardSlab η b D openChoice ∧ Local D ∧
      ∃ c C : ℝ, 0<c ∧ 0≤C ∧
        (∀ s ∈ Icc sLo sHi, idealArea D (physicalGuards η b openChoice) s = 0 ∨
          c ≤ idealArea D (physicalGuards η b openChoice) s) ∧
        ∀ᶠ r : ℝ in 𝓝[>] 0, RelOn
          (History.projected (fun z => terminalCoord η b (r,z))
            (forever D (physicalGuards η b openChoice) r))
          (idealArea D (physicalGuards η b openChoice)) (C*r) (Icc sLo sHi) := by
  filter_upwards [C_blocks] with η hη he
  obtain ⟨b,D,G,C,κ,X,s₀,margin,
    ha,L,hk,hctrl,hX,_,hbox,hs₀,_,hs,_,hcomp,hconv,hc'⟩ := hη he
  have hCompact : IsCompact (slab D) := isCompact_Icc.prod (hcomp.prod D.compact)
  have hConvex : Convex ℝ (slab D) := by
    rw [slab,hbox]
    exact (convex_Icc ..).prod (hconv.prod (convex_closedBall ..))
  have hw := physical_windows L hk hctrl G ha.axis_basis hX hbox hCompact hConvex
    ha.image_eq (openChoice_unique b) hc'
  obtain ⟨c,hc,hgap⟩ := compact_gap isCompact_Icc hw
  let f := fun (r : ℝ) (n : ℕ) (z : Base) => finiteLong η b n (r,z)
  let l := fun (r : ℝ) (z : Base) => terminalCoord η b (r,z)
  have h := ha.toPhysicalHistory
  have hg : ∀ᶠ r : ℝ in 𝓝[>] 0, agrees D (physicalGuards η b openChoice) r (f r) ∧
      (∀ n, Measurable (f r n)) ∧ Measurable (l r) ∧
      ∀ z ∈ forever D (physicalGuards η b openChoice) r,
        Tendsto (fun n => f r n z) atTop (𝓝 (l r z)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨fun n w z hl hk => physicalHistory_agrees h hr n w z hl hk,
      fun n => (finiteLong_m η b n).comp (measurable_const.prodMk measurable_id),
      (terminalCoord_m η b).comp (measurable_const.prodMk measurable_id),
      fun _ hz => physical_forever_tendsto h L hr hs₀ hs hz⟩
  obtain ⟨K,hK,hrel⟩ := History.C3 isCompact_Icc hw hg
  exact ⟨b,D,ha,L,c,K,hc,hK,hgap,hrel⟩

#print axioms C3_area
#print axioms MAIS.CoinLine.Parity.Original.original_827

end MAIS.CoinLine.ParityChart
