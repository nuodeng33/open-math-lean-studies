module

public import Observed

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

namespace Samples
open scoped Classical
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {A J : Finset (Dir E)} {N : ℕ}

def draws (μ : Measure E) (N : ℕ) := Measure.pi fun _ : Fin N => μ

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (draws μ N) := by
  unfold draws
  infer_instance

theorem product_mass [IsFiniteMeasure μ] (S : Set E) (N : ℕ) :
    (draws μ N).real {X | ∀ i, X i ∈ S} = μ.real S ^ N := by
  have he : {X : Fin N → E | ∀ i, X i ∈ S} = univ.pi (fun _ : Fin N => S) := by
    ext X; simp [Set.mem_pi]
  rw [he,draws,Measure.real_def,Measure.pi_pi,ENNReal.toReal_prod,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  rfl

theorem valid [IsProbabilityMeasure μ] (ha : ActiveRays lam μ A) (N : ℕ) :
    ∀ᵐ X ∂draws μ N, ∀ i, X i ∈ allowed lam A := by
  refine ae_all_iff.mpr fun i => ?_
  have hp := measurePreserving_eval (fun _ : Fin N => μ) i
  have hg : ∀ᵐ y ∂(draws μ N).map (Function.eval i), y ∈ allowed lam A := by
    rw [show (draws μ N).map (Function.eval i) = μ from hp.map_eq]
    exact ha.1.mono fun _ hy => member_allowed.mpr hy
  exact ae_of_ae_map hp.measurable.aemeasurable hg

def occupancy (lam : ℝ) (μ : Measure E) (N : ℕ) (J : Finset (Dir E)) : ℝ :=
  ∑ K ∈ J.powerset, (-1 : ℝ) ^ (J.card - K.card) *
    (μ.real {x | ‖x‖ ≤ lam} + ∑ u ∈ K, μ.real (ray lam u)) ^ N

theorem occupancy_exact [IsProbabilityMeasure μ] (hl : 0 < lam) (ha : ActiveRays lam μ A)
    (J : Finset (Dir E)) (N : ℕ) :
    (draws μ N).real {X | seen lam A X = J} = occupancy lam μ N J := by
  let B (K : Finset (Dir E)) := {X : Fin N → E | ∀ i, X i ∈ allowed lam K}
  have hm (K) : MeasurableSet (B K) := by
    unfold B
    rw [setOf_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (allowed_meas hl K)
  let f (K : Finset (Dir E)) (X : Fin N → E) :=
    (-1 : ℝ) ^ (J.card-K.card) * (B K).indicator (fun _ => (1:ℝ)) X
  let C := {X : Fin N → E | seen lam A X = J}
  have he : C.indicator (fun _ => (1:ℝ)) =ᵐ[draws μ N]
      (fun X => ∑ K ∈ J.powerset, f K X) := by
    filter_upwards [valid ha N] with X hx
    simpa only [C,f,B,Set.indicator,mem_setOf_eq,allowed_iff hx] using (invert J (seen lam A X)).symm
  have hi (K) (_ : K ∈ J.powerset) : Integrable (f K) (draws μ N) :=
    ((integrable_const _).indicator (hm K)).const_mul _
  have he' := integral_congr_ae he
  rw [integral_indicator_const _ (seen_meas hl N A J),smul_eq_mul,mul_one,
    integral_finsetSum _ hi] at he'
  refine he'.trans (Finset.sum_congr rfl fun K _ => ?_)
  unfold f
  rw [integral_const_mul,integral_indicator_const _ (hm K),smul_eq_mul,mul_one]
  unfold B
  rw [product_mass,allowed_mass hl]

/-- Empirical frequency divided by the actual sample count. -/
def empirical (lam : ℝ) (X : Fin N → E) (U : Dict E m) :=
  (∑ i, loss lam (X i) U) / N

def Best (lam : ℝ) (X : Fin N → E) (U : Dict E m) : Prop :=
  ∀ W : Dict E m, empirical lam X U ≤ empirical lam X W

theorem empirical_iff (hl : 0 < lam) (hn : 0 < N) (X : Fin N → E) (U : Dict E m) :
    Best lam X U ↔ Optimal lam (Measure.count.map X) U := by
  have hp : 0 < (N:ℝ) := by positivity
  simp only [Best,empirical,Optimal,discrete_objective X Measure.count hl,Measure.real_def,
    Measure.count_singleton,ENNReal.toReal_one,one_mul,div_le_div_iff_of_pos_right hp]

theorem active_observed (hl : 0 < lam) {X : Fin N → E} (hx : ∀ i, X i ∈ allowed lam A) :
    ActiveRays lam (Measure.count.map X) (seen lam A X) := by
  have hc := allowed_iff (K := seen lam A X) hx |>.mpr (Finset.Subset.refl _)
  constructor
  · have he : ∀ᵐ y ∂Measure.count.map X, y ∈ allowed lam (seen lam A X) :=
      (ae_map_iff (measurable_of_countable X).aemeasurable (allowed_meas hl _)).mpr
        (Eventually.of_forall hc)
    exact he.mono fun _ h => member_allowed.mp h
  intro u hu
  obtain ⟨_,i,hi⟩ := Finset.mem_filter.mp hu
  rw [Measure.map_apply (measurable_of_countable X) (ray_measurable hl u)]
  exact lt_of_lt_of_le (show 0 < Measure.count {i} by simp)
    (measure_mono (singleton_subset_iff.mpr hi))

def passes (V : Dict E m) (ε : ℝ) (J : Finset (Dir E)) :=
  ∀ I : Finset (Fin m), I.card ≤ needed J m (capUnion V ε I)

theorem hall_probability [IsProbabilityMeasure μ] [Nonempty (Dir E)]
    (hl : 0 < lam) (ha : ActiveRays lam μ A) (hm : A.card ≤ m) (hn : 0 < N)
    (V : Dict E m) (ε : ℝ) :
    (draws μ N).real {X | ∀ U, Best lam X U → Recovers V U ε} =
      ∑ J ∈ A.powerset with passes V ε J, occupancy lam μ N J := by
  let D := A.powerset.filter (passes V ε)
  let B (J : Finset (Dir E)) := {X : Fin N → E | seen lam A X = J}
  have he : {X : Fin N → E | ∀ U, Best lam X U → Recovers V U ε} =ᵐ[draws μ N]
      ⋃ J ∈ D, B J := by
    filter_upwards [valid ha N] with X hx
    have hs : seen lam A X ⊆ A := Finset.filter_subset _ _
    have hh := finite_recovery hl (discrete_moment X Measure.count) (active_observed hl hx)
      ((Finset.card_le_card hs).trans hm) V ε
    change (∀ U, Best lam X U → Recovers V U ε) ↔ X ∈ ⋃ J ∈ D, B J
    simp_rw [empirical_iff hl hn]
    rw [hh]
    constructor
    · exact fun h => mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,h⟩,rfl⟩
    intro h
    obtain ⟨J,hJ,hX⟩ := mem_iUnion₂.mp h
    rw [show seen lam A X = J from hX]
    exact (Finset.mem_filter.mp hJ).2
  have hd : (↑D : Set (Finset (Dir E))).PairwiseDisjoint B := by
    intro J _ K _ h
    exact Set.disjoint_left.mpr fun X hx hy => h ((show seen lam A X = J from hx).symm.trans hy)
  rw [measureReal_congr he,measureReal_biUnion_finset hd (fun J _ => seen_meas hl N A J)
    (fun _ _ => measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun J _ => occupancy_exact hl ha J N

#print axioms occupancy_exact
#print axioms hall_probability
end Samples
end Dictionary
