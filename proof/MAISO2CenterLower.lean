module

public import O2PalomarNumerals

public import MAISO2Midrange

@[expose] public section

/-! Any randomized estimator must pay the diameter-pair bound. The
probability measure on outputs is arbitrary; auxiliary tables at graphs
other than the output graph are ignored and have no effect on the game. -/
open Set MeasureTheory
open scoped BigOperators Classical ENNReal
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

abbrev Report (K : G → Type) := G × (∀ i, Table (K i))
abbrev Randomized (K : G → Type) := {μ : Measure (Report K) // IsProbabilityMeasure μ}
abbrev Family (K : G → Type) := ∀ i, Set (Table (K i))

def cost (i : G) (x : Table (K i)) (a : Report K) :=
  if a.1 = i then dist (a.2 i) x else 1

def E (μ : Randomized K) (i : G) (x : Table (K i)) :=
  ∫ a, cost i x a ∂μ.val

def bounds (C : Family K) := {t : ℝ | ∃ μ : Randomized K, ∀ i, ∀ x ∈ C i, E μ i x ≤ t}

def radius (C : Family K) := sInf (bounds C)

def weight (C : Family K) (i : G) :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  (1-Metric.diam (C i)/2)⁻¹
def total (C : Family K) := ∑ i, weight C i
def formula (C : Family K) := 1 - (total C)⁻¹

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem weight_pos (C : Family K) (i : G) : 0 < weight C i :=
  inv_pos.mpr (by linarith [width_le (C i)])

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem total_pos [Nonempty G] (C : Family K) : 0 < total C :=
  Finset.sum_pos (fun i _ => weight_pos C i) Finset.univ_nonempty

omit [Fintype G] in
theorem cost_measurable (i : G) (x : Table (K i)) : Measurable (cost (K:=K) i x) := by
  have hs : MeasurableSet {a : Report K | a.1 = i} :=
    measurable_fst (measurableSet_singleton i)
  have hf : Measurable (fun a : Report K => a.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact Measurable.ite hs (hf.dist measurable_const) measurable_const

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem cost_bounds (i : G) (x : Table (K i)) (a : Report K) :
    cost i x a ∈ Icc (0:ℝ) 1 := by
  unfold cost
  split
  · exact ⟨dist_nonneg,table_dist _ _⟩
  · exact ⟨zero_le_one,le_rfl⟩

omit [Fintype G] in
theorem cost_int (μ : Randomized K) (i : G) (x : Table (K i)) :
    Integrable (cost i x) μ.val := by
  letI := μ.property
  refine (integrable_const (1:ℝ)).mono' (cost_measurable i x).aestronglyMeasurable ?_
  filter_upwards with a
  obtain ⟨hl,hu⟩ := cost_bounds i x a
  rwa [Real.norm_eq_abs,abs_of_nonneg hl]

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
/-- A pointwise dual certificate: only the chosen graph contributes. -/
theorem point_bound (C : Family K) (x y : ∀ i, Table (K i))
    (he : ∀ i, dist (x i) (y i) = Metric.diam (C i)) (a : Report K) :
    (∑ i, weight C i * (2 - (cost i (x i) a + cost i (y i) a))) ≤ 2 := by
  rw [Finset.sum_eq_single_of_mem a.1 (Finset.mem_univ _)]
  · have ht := dist_triangle (x a.1) (a.2 a.1) (y a.1)
    rw [he,dist_comm (x a.1)] at ht
    simp only [cost,if_true,weight,inv_mul_eq_div]
    exact (div_le_iff₀ (by linarith [width_le (C a.1)])).mpr (by linarith)
  · intro i _ hn
    norm_num [cost,Ne.symm hn]

theorem lower [Nonempty G] {C : Family K} (hc : ∀ i, IsCompact (C i))
    (hn : ∀ i, (C i).Nonempty) {t : ℝ} (ht : t ∈ bounds C) : formula C ≤ t := by
  obtain ⟨μ,hμ⟩ := ht
  letI := μ.property
  choose x hx y hy he using fun i => corners (hc i) (hn i)
  let f := fun i (a : Report K) => weight C i * (2-(cost i (x i) a + cost i (y i) a))
  have hi (i : G) : Integrable (f i) μ.val :=
    ((integrable_const (2:ℝ)).sub ((cost_int μ i (x i)).add (cost_int μ i (y i)))).const_mul _
  have hu : (∑ i, ∫ a, f i a ∂μ.val) ≤ 2 := by
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    simpa using integral_mono (integrable_finsetSum _ (fun i _ => hi i))
      (integrable_const (2:ℝ)) (point_bound C x y he)
  have haux : total C * (2-2*t) ≤ 2 := by
    unfold total
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum ?_) hu
    intro i _
    unfold f
    rw [integral_const_mul,integral_sub (integrable_const (2:ℝ))
      (show Integrable (fun a => cost i (x i) a + cost i (y i) a) μ.val from
        (cost_int μ i (x i)).add (cost_int μ i (y i))),
      integral_add (cost_int μ i (x i)) (cost_int μ i (y i))]
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    exact mul_le_mul_of_nonneg_left (by
      have hl := hμ i _ (hx i)
      have hr := hμ i _ (hy i)
      unfold E at hl hr
      linarith) (weight_pos C i).le
  have hz : 1-t ≤ (total C)⁻¹ := by
    rw [← one_div,le_div_iff₀ (total_pos C)]
    linarith
  unfold formula
  linarith

#print axioms lower

end
end MAIS.O2.Radius
