module

public import MAISO2Ambient

@[expose] public section

/-! Ambient alphabet: sharp attainment, arbitrary valid output labels, and
at most two points in each nonempty graph fiber. -/
open Set MeasureTheory
open scoped BigOperators Classical ENNReal
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]


def freq (C : Family K) (i : G) := wt C i / mass C

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem freq_nn {C : Family K} (hn : active C) (i : G) : 0 ≤ freq C i :=
  div_nonneg (wt_nn C i) (mass_pos hn).le

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem freq_sum {C : Family K} (hn : active C) : ∑ i, freq C i = 1 := by
  simp only [freq,← Finset.sum_div]
  exact div_self (mass_pos hn).ne'

def chooseMixed {C : Family K} (hn : active C) (z : ∀ i, Table (K i)) : Randomized K :=
  ⟨∑ j, ENNReal.ofReal (freq C j) • Measure.dirac ((j,z) : Report K),by
    constructor
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (freq_nn hn j)),freq_sum hn,
      ENNReal.ofReal_one]⟩

theorem mixed_error {C : Family K} (hn : active C) (z : ∀ i, Table (K i)) (i : G)
    (x : Table (K i)) :
    E (chooseMixed hn z) i x = 1 - freq C i * (1 - dist (z i) x) := by
  let m := fun j => ENNReal.ofReal (freq C j) • Measure.dirac ((j,z) : Report K)
  have hi (j : G) : Integrable (cost i x) (m j) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change (∫ a, cost i x a ∂(∑ j, m j)) = _
  rw [integral_finsetSum_measure (fun j _ => hi j)]
  simp only [m,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (freq_nn hn _),
    smul_eq_mul]
  have h : (∑ j, freq C j * (1-cost i x (j,z))) = freq C i * (1-dist (z i) x) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [cost]
    · intro j _ hne; simp [cost,hne]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,freq_sum hn] at h
  linarith

theorem upper_mixed {C : Family K} (hc : ∀ i, IsCompact (C i))
    (hn : active C) : score C ∈ bounds C := by
  have hh (i : G) : ∃ z : Table (K i), ∀ x ∈ C i, dist z x ≤ Metric.diam (C i)/2 := by
    by_cases h : (C i).Nonempty
    · exact midrange (hc i) h
    · exact ⟨zeroTable _,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose z hz using hh
  refine ⟨chooseMixed hn z,?_⟩
  intro i x hx
  rw [mixed_error,score,if_pos hn]
  apply sub_le_sub_left
  calc
    _ = freq C i * (1-Metric.diam (C i)/2) := by
      have hh : 0 < 1-Metric.diam (C i)/2 := by linarith [width_le (C i)]
      unfold freq
      rw [wt,if_pos (show (C i).Nonempty from ⟨x,hx⟩)]
      unfold weight
      rw [div_mul_eq_mul_div,inv_mul_cancel₀ hh.ne',one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left (hz i x hx) _) (freq_nn hn i)


theorem ambient {C : Family K} (hc : ∀ i, IsCompact (C i)) (hn : active C) :
    IsLeast (bounds C) (score C) ∧
    radius C = 1 - (∑ i, if (C i).Nonempty then (1-Metric.diam (C i)/2)⁻¹ else 0)⁻¹ := by
  have h : IsLeast (bounds C) (score C) := by
    refine ⟨upper_mixed hc hn,?_⟩
    rintro t ⟨μ,hμ⟩
    exact safe_lower hc hn (safe_E C μ) hμ
  exact ⟨h,h.csInf_eq.trans (if_pos hn)⟩

theorem all_upper [Nonempty G] {C : Family K} (hc : ∀ i, IsCompact (C i)) :
    score C ∈ bounds C := by
  by_cases hn : active C
  · exact upper_mixed hc hn
  · exact ⟨⟨Measure.dirac ((Classical.arbitrary G,fun i => zeroTable _) : Report K),
       inferInstance⟩,fun i x hx => (hn ⟨i,x,hx⟩).elim⟩

omit [Fintype G] in
theorem E_bound (μ : Randomized K) (i : G) (x : Table (K i)) :
    E μ i x ∈ Icc (0:ℝ) 1 := by
  letI := μ.property
  refine ⟨integral_nonneg (fun a => (cost_bounds i x a).1),?_⟩
  simpa [E] using integral_mono (cost_int μ i x) (integrable_const (1:ℝ))
    (fun a => (cost_bounds i x a).2)

theorem score_nn [Nonempty G] {C : Family K} (hc : ∀ i, IsCompact (C i)) :
    0 ≤ score C := by
  by_cases hn : active C
  · obtain ⟨μ,h⟩ := upper_mixed hc hn
    obtain ⟨i,x,hx⟩ := hn
    exact (E_bound μ i x).1.trans (h i x hx)
  · simp [score,hn]

def small (C : Family K) := ∀ i, ∃ x y : Table (K i), C i ⊆ {x,y}

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem small_compact {C : Family K} (h : small C) (i : G) : IsCompact (C i) := by
  obtain ⟨x,y,hxy⟩ := h i
  exact ((finite_singleton y |>.insert x).subset hxy).isCompact

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem thin {C : Family K} (hc : ∀ i, IsCompact (C i)) (hn : active C) :
    ∃ D : Family K, D ≤ C ∧ small D ∧ active D ∧ score D = score C := by
  have hh (i : G) : ∃ d : Set (Table (K i)), d ⊆ C i ∧
      (∃ x y : Table (K i), d ⊆ {x,y}) ∧
      (d.Nonempty ↔ (C i).Nonempty) ∧ Metric.diam d = Metric.diam (C i) := by
    by_cases h : (C i).Nonempty
    · obtain ⟨x,hx,y,hy,hd⟩ := pair_subset (hc i) h
      refine ⟨{x,y},?_,⟨x,y,le_rfl⟩,iff_of_true (by simp) h,hd⟩
      exact insert_subset hx (singleton_subset_iff.mpr hy)
    · exact ⟨C i,le_rfl,⟨zeroTable _,zeroTable _,by simp [not_nonempty_iff_eq_empty.mp h]⟩,
        Iff.rfl,rfl⟩
  choose D hd hs hn' he using hh
  have ha : active D := hn.imp (fun i h => (hn' i).mpr h)
  refine ⟨D,hd,hs,ha,?_⟩
  simp only [score,if_pos ha,if_pos hn,mass,wt,hn',weight,he]

#print axioms ambient
#print axioms thin

end
end MAIS.O2.Radius
