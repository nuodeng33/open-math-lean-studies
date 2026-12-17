module

public import MAISO2CenterLower

@[expose] public section

/-! Exact randomized radius on any nonempty finite list of represented
graphs, with compact nonempty sets of legal CPTs on each graph. -/
open Set MeasureTheory
open scoped BigOperators Classical ENNReal
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

def prob (C : Family K) (i : G) := weight C i / total C

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem prob_pos [Nonempty G] (C : Family K) (i : G) : 0 < prob C i :=
  div_pos (weight_pos C i) (total_pos C)

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem prob_sum [Nonempty G] (C : Family K) : ∑ i, prob C i = 1 := by
  simp only [prob,← Finset.sum_div]
  exact div_self (total_pos C).ne'

def chooseCenter [Nonempty G] (C : Family K) (z : ∀ i, Table (K i)) : Randomized K :=
  ⟨∑ j, ENNReal.ofReal (prob C j) • Measure.dirac ((j,z) : Report K),by
    constructor
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (prob_pos C j).le),prob_sum,
      ENNReal.ofReal_one]⟩

theorem center_error [Nonempty G] (C : Family K) (z : ∀ i, Table (K i)) (i : G)
    (x : Table (K i)) :
    E (chooseCenter C z) i x = 1 - prob C i * (1 - dist (z i) x) := by
  let m := fun j => ENNReal.ofReal (prob C j) • Measure.dirac ((j,z) : Report K)
  have hi (j : G) : Integrable (cost i x) (m j) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change (∫ a, cost i x a ∂(∑ j, m j)) = _
  rw [integral_finsetSum_measure (fun j _ => hi j)]
  simp only [m,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (prob_pos C _).le,
    smul_eq_mul]
  have h : (∑ j, prob C j * (1-cost i x (j,z))) = prob C i * (1-dist (z i) x) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [cost]
    · intro j _ hne; simp [cost,hne]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,prob_sum] at h
  linarith

theorem upper [Nonempty G] {C : Family K} (hc : ∀ i, IsCompact (C i))
    (hn : ∀ i, (C i).Nonempty) : formula C ∈ bounds C := by
  choose z hz using fun i => midrange (hc i) (hn i)
  refine ⟨chooseCenter C z,?_⟩
  intro i x hx
  rw [center_error,formula]
  apply sub_le_sub_left
  calc
    _ = prob C i * (1-Metric.diam (C i)/2) := by
      have hh : 0 < 1-Metric.diam (C i)/2 := by linarith [width_le (C i)]
      unfold prob weight
      rw [div_mul_eq_mul_div,inv_mul_cancel₀ hh.ne',one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left (hz i x hx) _) (prob_pos C i).le

theorem exact_radius [Nonempty G] {C : Family K} (hc : ∀ i, IsCompact (C i))
    (hn : ∀ i, (C i).Nonempty) :
    IsLeast (bounds C) (formula C) ∧ radius C = 1 - (∑ i, (1-Metric.diam (C i)/2)⁻¹)⁻¹ := by
  have h : IsLeast (bounds C) (formula C) :=
    ⟨upper hc hn, fun _ ht => lower hc hn ht⟩
  exact ⟨h,h.csInf_eq⟩

theorem two_per_graph [Nonempty G] {C : Family K} (hc : ∀ i, IsCompact (C i))
    (hn : ∀ i, (C i).Nonempty) :
    ∃ x y : ∀ i, Table (K i), (∀ i, x i ∈ C i ∧ y i ∈ C i) ∧
      radius (K:=K) (fun i => {x i,y i}) = radius C := by
  choose x hx y hy he using fun i => pair_subset (hc i) (hn i)
  refine ⟨x,y,fun i => ⟨hx i,hy i⟩,?_⟩
  let P : Family K := fun i => {x i,y i}
  have hp (i : G) : IsCompact (P i) := (isCompact_singleton (x:=y i)).insert (x i)
  have hpn (i : G) : (P i).Nonempty := ⟨x i,by simp [P]⟩
  rw [(exact_radius hp hpn).2,(exact_radius hc hn).2]
  simp only [P,he]

#print axioms center_error
#print axioms exact_radius
#print axioms two_per_graph

end
end MAIS.O2.Radius
