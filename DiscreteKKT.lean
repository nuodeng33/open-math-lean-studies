module

public import Merge

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable [MeasurableSpace E] [BorelSpace E] (X : ι → E) (ν : Measure ι) [IsFiniteMeasure ν]

omit [InnerProductSpace ℝ E] in
theorem discrete_moment : Moment (ν.map X) := by
  apply (integrable_map_measure _ (measurable_of_countable X).aemeasurable).mpr
  · exact Integrable.of_finite
  · fun_prop

theorem discrete_objective (hl : 0 < lam) (U : Dict E m) :
    objective lam (ν.map X) U = ∑ i, ν.real {i} * loss lam (X i) U := by
  unfold objective
  rw [integral_map (measurable_of_countable X).aemeasurable (loss_datum U hl).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  rfl

omit [InnerProductSpace ℝ E] in
theorem discrete_witness (P : E → Prop) :
    (∃ A : Set E, MeasurableSet A ∧ 0 < ν.map X A ∧ ∀ x ∈ A, P x) ↔
      ∃ i, 0 < ν.real {i} ∧ P (X i) := by
  constructor
  · rintro ⟨A,hA,hp,h⟩
    rw [Measure.map_apply (measurable_of_countable X) hA] at hp
    by_contra hx
    have hne : ∀ᵐ i ∂ν, X i ∉ A := ae_iff_of_countable.mpr
      (fun i hi he => hx ⟨i,ENNReal.toReal_pos hi (measure_ne_top _ _),h _ he⟩)
    have hn : ν (X ⁻¹' A) = 0 := by
      change ν {i | X i ∈ A} = 0
      simpa using ae_iff.mp hne
    exact hp.ne' hn
  rintro ⟨i,hp,h⟩
  refine ⟨{X i},measurableSet_singleton _,?_,fun y hy => (mem_singleton_iff.mp hy).symm ▸ h⟩
  rw [Measure.map_apply (measurable_of_countable X) (measurableSet_singleton _)]
  have hi : 0 < ν {i} := by
    by_contra! hx
    simp [Measure.real_def, nonpos_iff_eq_zero.mp hx] at hp
  exact hi.trans_le (measure_mono (singleton_subset_iff.mpr rfl))

theorem discrete_live (U : Dict E m) (j : Fin m) :
    Live lam (ν.map X) U j ↔
      ∃ i, 0 < ν.real {i} ∧ ∃ z, Minimizes lam (X i) U z ∧ 0 < z j :=
  discrete_witness X ν _

/- Raw variables; in Euclidean coordinates all inner products expand
    to sums of real products. No inverse, square root, expectation or infimum. -/
namespace Algebraic

def UnitColumns (A : Fin m → E) : Prop := ∀ j, ⟪A j,A j⟫ = 1

def residual (x : E) (A : Fin m → E) (z : Code m) := x - ∑ j, z j • A j

def Stationary (lam : ℝ) (x : E) (A : Fin m → E) (z : Code m) : Prop :=
  (∀ j, 0 ≤ z j) ∧ (∀ j, ⟪residual x A z,A j⟫ ≤ lam) ∧
    ∀ j, z j * (lam - ⟪residual x A z,A j⟫) = 0

def value (lam : ℝ) (x : E) (A : Fin m → E) (z : Code m) : ℝ :=
  ⟪residual x A z,residual x A z⟫ / 2 + lam * ∑ j, z j

def Graph (lam : ℝ) (X : ι → E) (p : ι → ℝ) (A : Fin m → E) (r : ℝ) : Prop :=
  UnitColumns A ∧ ∃ Z : ι → Code m, (∀ i, Stationary lam (X i) A (Z i)) ∧
    r = ∑ i, p i * value lam (X i) A (Z i)

def raw (U : Dict E m) : Fin m → E := fun j => U j

omit [MeasurableSpace E] [BorelSpace E] in
theorem unit_iff {A : Fin m → E} : UnitColumns A ↔ ∃ U : Dict E m, raw U = A := by
  constructor
  · intro h
    refine ⟨fun j => ⟨A j,?_⟩,rfl⟩
    have hi := h j
    rw [real_inner_self_eq_norm_sq] at hi
    rw [Metric.mem_sphere,dist_zero_right]
    nlinarith [norm_nonneg (A j)]
  rintro ⟨U,rfl⟩ j
  simp [raw,real_inner_self_eq_norm_sq]

omit [MeasurableSpace E] [BorelSpace E] in
theorem stationary (hl : 0 < lam) :
    Stationary lam y (raw U) z ↔ Minimizes lam y U z := by
  constructor
  · rintro ⟨hz,hv,ht⟩
    exact (kkt_iff hl hz).mpr ⟨hv,fun i hi =>
      (sub_eq_zero.mp ((mul_eq_zero.mp (ht i)).resolve_left hi.ne')).symm⟩
  intro hz
  obtain ⟨hv,ht⟩ := kkt hl hz
  refine ⟨hz.1,hv,fun i => ?_⟩
  rcases (show 0 ≤ z i from hz.1 i).eq_or_lt with he|hp
  · rw [← he,zero_mul]
  exact mul_eq_zero_of_right _ (sub_eq_zero.mpr (ht i hp).symm)

omit [MeasurableSpace E] [BorelSpace E] in
theorem value_eq : value lam y (raw U) z = cost lam y U z := by
  rw [value,real_inner_self_eq_norm_sq]
  rfl

theorem graph (hl : 0 < lam) {A : Fin m → E} {r : ℝ} :
    Graph lam X (fun i => ν.real {i}) A r ↔
      ∃ U : Dict E m, raw U = A ∧ r = objective lam (ν.map X) U := by
  constructor
  · rintro ⟨hA,Z,hZ,rfl⟩
    obtain ⟨U,rfl⟩ := unit_iff.mp hA
    refine ⟨U,rfl,?_⟩
    rw [discrete_objective X ν hl U]
    exact Finset.sum_congr rfl fun i _ => by rw [value_eq,((stationary hl).mp (hZ i)).2]
  rintro ⟨U,rfl,rfl⟩
  choose Z hZ using fun i => min_exists hl (X i) U
  refine ⟨unit_iff.mpr ⟨U,rfl⟩,Z,fun i => (stationary hl).mpr (hZ i),?_⟩
  rw [discrete_objective X ν hl U]
  exact Finset.sum_congr rfl fun i _ => by rw [value_eq,(hZ i).2]

#print axioms discrete_live
#print axioms graph
end Algebraic
end Dictionary
