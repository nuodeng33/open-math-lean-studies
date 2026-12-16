import ParityHistRelative
/-! Finite covering of the real terminal axis. Choose one density at
a time with a measurable disjointification, never density values
depending jointly on the radial and terminal coordinates. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set MeasureTheory Filter
open MAIS.CoinLine.ParityChart
open scoped Classical

def RelOn (μ : Measure ℝ) (p : ℝ → ℝ) (e : ℝ) (T : Set ℝ) :=
  ∃ q : ℝ → ℝ, Measurable q ∧ μ.restrict T = ParityChart.density (volume.restrict T) q ∧
    ∀ᵐ s ∂volume.restrict T, 0 ≤ p s ∧ 0 ≤ q s ∧ |q s - p s| ≤ e*p s

variable {μ : Measure ℝ} {p : ℝ → ℝ} {e e' : ℝ} {T U : Set ℝ}

theorem RelOn.weaken (h : RelOn μ p e T) (he : e ≤ e') : RelOn μ p e' T := by
  obtain ⟨q,mq,hq,h⟩ := h
  exact ⟨q,mq,hq,h.mono fun s hs => ⟨hs.1,hs.2.1,
    hs.2.2.trans (mul_le_mul_of_nonneg_right he hs.1)⟩⟩

theorem RelOn.restrict (h : RelOn μ p e T) (hu : MeasurableSet U) (hs : U ⊆ T) :
    RelOn μ p e U := by
  obtain ⟨q,mq,hq,h⟩ := h
  refine ⟨q,mq,?_,ae_mono (Measure.restrict_mono hs le_rfl) h⟩
  rw [← Measure.restrict_restrict_of_subset hs,hq,ParityChart.density,
    restrict_withDensity hu,Measure.restrict_restrict_of_subset hs]
  rfl

theorem rel_empty (μ : Measure ℝ) (p : ℝ → ℝ) (e : ℝ) :
    RelOn μ p e ∅ := by
  refine ⟨0,measurable_const,?_,?_⟩
  · simp [ParityChart.density]
  · simp

theorem RelOn.join (h : RelOn μ p e T) (h' : RelOn μ p e U)
    (ht : MeasurableSet T) (hu : MeasurableSet U) : RelOn μ p e (T ∪ U) := by
  obtain ⟨q,mq,hq,ha⟩ := h
  obtain ⟨s,ms,hs,hb⟩ := h'.restrict (hu.diff ht) diff_subset
  let f := T.piecewise q s
  have eq (x : ℝ) (hx : x ∈ T) : f x = q x := Set.piecewise_eq_of_mem T q s hx
  have ne (x : ℝ) (hx : x ∈ U \ T) : f x = s x := Set.piecewise_eq_of_notMem T q s hx.2
  rw [← show T ∪ (U \ T) = T ∪ U by ext; simp]
  refine ⟨f,mq.piecewise ht ms,?_,?_⟩
  · rw [ParityChart.density,←restrict_withDensity (ht.union (hu.diff ht)),
      Measure.restrict_union_congr, hq, hs, ParityChart.density, ParityChart.density,
      restrict_withDensity ht,restrict_withDensity (hu.diff ht)]
    constructor
    · apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem ht] with x hx
      rw [eq x hx]
    · apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem (hu.diff ht)] with x hx
      rw [ne x hx]
  · rw [ae_restrict_union_iff]
    constructor
    · filter_upwards [ae_restrict_mem ht,ha] with x hx hq'
      rw [eq x hx];exact hq'
    · filter_upwards [ae_restrict_mem (hu.diff ht),hb] with x hx hs'
      rw [ne x hx];exact hs'

theorem rel_union {α : Type*} (A : Finset α) (E : α → Set ℝ)
    (hm : ∀ i ∈ A, MeasurableSet (E i)) (hr : ∀ i ∈ A, RelOn μ p e (E i)) :
    RelOn μ p e (⋃ i ∈ A, E i) := by
  induction A using Finset.induction_on with
  | empty => simpa using rel_empty μ p e
  | @insert i A h ih =>
    have hma : ∀ j ∈ A, MeasurableSet (E j) := fun j hj => hm j (Finset.mem_insert_of_mem hj)
    rw [Finset.set_biUnion_insert]
    exact (hr i (Finset.mem_insert_self _ _)).join
      (ih hma (fun j hj => hr j (Finset.mem_insert_of_mem hj)))
      (hm i (Finset.mem_insert_self _ _)) (MeasurableSet.biUnion A.countable_toSet hma)

end MAIS.CoinLine.Parity.History

