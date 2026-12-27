module

public import StructureCompetition.SharedReadout.Envelope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Continuous angular weights

Transport [0,π] to the line by integration. Midpoints in this
coordinate give a menu for the upper bound. A cover by ordinary
intervals in the same coordinate gives the converse estimate.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Real Set MeasureTheory Filter Topology
noncomputable section

def mass (g : ℝ → ℝ) (s : ℝ) := ∫ x in (0:ℝ)..s, g x

lemma mass_zero (g : ℝ → ℝ) : mass g 0 = 0 := by simp [mass]

variable {g : ℝ → ℝ} {δ : ℝ} {k : ℕ}

lemma mass_continuous (hg : Continuous g) : Continuous (mass g) :=
  intervalIntegral.continuous_primitive hg.intervalIntegrable 0

theorem mass_mean (hg : Continuous g) (s t : ℝ) :
    ∃ u ∈ uIcc s t, mass g t - mass g s = g u * (t-s) := by
  obtain ⟨u,hu,h⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    (a := s) (b := t) (μ := volume) hg.continuousOn
    (continuous_const.intervalIntegrable s t) (fun _ _ => (zero_le_one : (0:ℝ) ≤ 1))
  refine ⟨u,hu,?_⟩
  rw [mass,mass,intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)]
  simpa only [mul_one,intervalIntegral.integral_const,smul_eq_mul] using h

theorem mass_mono (hg : Continuous g) (h : ∀ t, 0 ≤ g t) : Monotone (mass g) := by
  intro s t hst
  obtain ⟨u,_,hu⟩ := mass_mean hg s t
  exact sub_nonneg.mp (hu.symm ▸ mul_nonneg (h u) (sub_nonneg.mpr hst))

lemma mass_distance (hg : Continuous g) (h : ∀ t, 0 ≤ g t) (s t : ℝ) :
    ∃ u ∈ uIcc s t, |mass g t - mass g s| = g u * |t-s| := by
  obtain ⟨u,hu,he⟩ := mass_mean hg s t
  exact ⟨u,hu,by rw [he,abs_mul,abs_of_nonneg (h u)]⟩

lemma mass_pos (hg : Continuous g) (h : ∀ t, 0 < g t) : 0 < mass g π := by
  obtain ⟨u,_,he⟩ := mass_mean hg 0 π
  rw [mass_zero,sub_zero,sub_zero] at he
  exact he.symm ▸ mul_pos (h u) pi_pos

lemma mass_mesh (hk : 0 < k) (hg : Continuous g) (h : ∀ t, 0 ≤ g t) :
    ∃ c : Fin k → ℝ, (∀ i, c i ∈ Icc (0:ℝ) π) ∧
      ∀ t ∈ Icc (0:ℝ) π, ∃ i, |mass g t - mass g (c i)| ≤ mass g π / (2*k) := by
  let r := mass g π / (2*k)
  have hm := mass_mono hg h
  have hr : 0 ≤ r := div_nonneg ((mass_zero g).symm.trans_le (hm pi_pos.le)) (by positivity)
  have he : 2 * (k:ℝ) * r = mass g π := by
    unfold r
    have hk' : (k:ℝ) ≠ 0 := by positivity
    field_simp
  have hm' (i : Fin k) : midpointNode 0 r i.val ∈ Icc (mass g 0) (mass g π) := by
    have hi : (i.val:ℝ)+1 ≤ k := by exact_mod_cast i.isLt
    rw [mass_zero,midpointNode]
    constructor
    · positivity
    · nlinarith
  choose c hc hce using fun i => intermediate_value_Icc pi_pos.le
    (mass_continuous hg).continuousOn (hm' i)
  refine ⟨c,hc,?_⟩
  intro t ht
  have hI : mass g t ∈ Icc (0:ℝ) (0+2*(k:ℝ)*r) := by
    rw [he,zero_add]
    exact ⟨(mass_zero g).symm.trans_le (hm ht.1),hm ht.2⟩
  obtain ⟨i,hi⟩ := midpoint_mesh hk hI
  exact ⟨i,by rw [hce]; exact hi⟩

theorem cover_length {a b : ℝ} (c r : Fin k → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ t ∈ Icc a b, ∃ i, |t - c i| ≤ r i) :
    b - a ≤ ∑ i, 2 * r i := by
  let J := fun i => Icc (c i - r i) (c i + r i)
  have hs : Icc a b ⊆ ⋃ i, J i := by
    intro x hx
    obtain ⟨i,hi⟩ := h x hx
    rw [abs_le] at hi
    exact mem_iUnion.mpr ⟨i,by constructor <;> linarith⟩
  have hf : volume (⋃ i, J i) ≠ ⊤ := by
    refine ne_of_lt ((measure_iUnion_fintype_le volume J).trans_lt ?_)
    exact ENNReal.sum_lt_top.mpr fun i _ => isCompact_Icc.measure_lt_top
  have hz (i : Fin k) : volume.real (J i) = 2 * r i := by
    have := hr i
    rw [show J i = Icc (c i - r i) (c i + r i) from rfl,
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hv := (measureReal_mono hs hf).trans (measureReal_iUnion_fintype_le J)
  rw [Real.volume_real_Icc] at hv
  exact (le_max_left _ _).trans (hv.trans_eq (Finset.sum_congr rfl (fun i _ => hz i)))

theorem mass_cover_length {a b : ℝ} (hab : a ≤ b) (hg : Continuous g)
    (c r : Fin k → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ t ∈ Icc a b, ∃ i, |mass g t - mass g (c i)| ≤ r i) :
    mass g b - mass g a ≤ ∑ i, 2 * r i := by
  refine cover_length (fun i => mass g (c i)) r hr ?_
  intro y hy
  obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hab (mass_continuous hg).continuousOn hy
  exact h t ht

end
end StructureCompetition.SharedReadout
