module

public import RarePopulation
public import Occupancy

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace Classical
namespace Dictionary.Rare
variable {t l : ℕ}

open Samples

def miss (t l : ℕ) : Set (Space t l) :=
  {y | y ≠ (feature (center : Atom t l) : Space t l)} ∩ Set.range datum

theorem miss_meas (t l : ℕ) : MeasurableSet (miss t l) :=
  (measurableSet_singleton _).compl.inter (Set.finite_range _).measurableSet

theorem miss_prob (ht : 2 ≤ t) (hl : 1 ≤ l) : (law t l).real (miss t l) = 1-a t l := by
  rw [← missing ht hl]
  have he : datum ⁻¹' miss t l = datum ⁻¹' {y | y ≠ (feature (center : Atom t l) : Space t l)} := by
    ext x
    exact ⟨fun h => h.1,fun h => ⟨h,mem_range_self _⟩⟩
  rw [law,Measure.real_def,Measure.real_def,
    Measure.map_apply (measurable_of_countable datum) (miss_meas t l),
    Measure.map_apply (measurable_of_countable datum) (show MeasurableSet {y | y ≠ (feature (center : Atom t l) : Space t l)} from (measurableSet_singleton _).compl),he]

def omitCenter (g : Fin t) (l : ℕ) : Dict (Space t l) (width t l) := fun j =>
  let i : Atom t l := pos.symm j
  feature (if i = center then extra g else i)

theorem fails (hl : 1 ≤ l) (g : Fin t) : ¬ Recovers (truth t l) (omitCenter g l) (1/10) := by
  rintro ⟨τ,hτ⟩
  let i : Atom t l := pos.symm (τ (pos center))
  let j := if i = center then extra g else i
  have hj : j ≠ center := by
    unfold j
    split
    · simp [center,extra]
    assumption
  have he := hτ (pos center)
  rw [at_pos] at he
  change 1-1/10 ≤ ⟪(feature j : Space t l),(feature (center : Atom t l):Space t l)⟫ at he
  linarith [((le_abs_self _).trans (coherence hl j center hj)).trans_lt (scale_lt hl)]

theorem avoids {N : ℕ} (X : Fin N → Space t l) (hs : ∀ i, X i ∈ miss t l) (g : Fin t) :
    Best (1/2) X (omitCenter g l) := by
  have he (y : Space t l) (hy : y ∈ miss t l) :
      loss (1/2) y (omitCenter g l) = radial (1/2) ‖y‖ := by
    obtain ⟨h,x,rfl⟩ := hy
    have hn : label x ≠ center := by
      cases x with
      | inl i =>
        intro hi
        change i = center at hi
        apply h
        rw [solo,hi]
      | inr v => simp [label,extra,center]
    refine (radial_iff (by norm_num)).mpr fun _ => ⟨pos (label x),?_⟩
    simp only [omitCenter,Equiv.symm_apply_apply,if_neg hn,radial_data]
  intro W
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    (he (X i) (hs i)).trans_le (radial_bound (U := W) (by norm_num))) (Nat.cast_nonneg N)

theorem failure_mass (ht : 2 ≤ t) (hl : 1 ≤ l) (N : ℕ) :
    (draws (law t l) N).real {X | ∀ U, Best (1/2) X U → Recovers (truth t l) U (1/10)}
      ≤ 1-(1-a t l)^N := by
  letI := law_prob ht hl
  let S := {X : Fin N → Space t l | ∀ i, X i ∈ miss t l}
  have hs : MeasurableSet S := by
    unfold S
    rw [setOf_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i (miss_meas t l)
  have hm : (draws (law t l) N).real S = (1-a t l)^N :=
    (product_mass (μ := law t l) (miss t l) N).trans (by rw [miss_prob ht hl])
  refine le_trans (measureReal_mono ?_) (show (draws (law t l) N).real Sᶜ = _ from ?_).le
  · intro X hx hX
    let g : Fin t := ⟨0,by omega⟩
    exact fails hl g (hx _ (avoids X hX g))
  rw [measureReal_compl hs,probReal_univ,hm]

theorem exponential (ht : 2 ≤ t) (hl : 1 ≤ l) {N : ℕ} {η : ℝ}
    (hs : 1 - η ≤ (draws (law t l) N).real
      {X | ∀ U, Best (1/2) X U → Recovers (truth t l) U (1/10)}) :
    (2^ (width t l+3) - (1:ℝ)) * Real.log (1/η) ≤ N := by
  let u := 2^(width t l+3) - (1:ℝ)
  have hu : 0 < u := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have hx : 0 < 1-a t l := by linarith [(a_bound t l).2]
  have hy : (1 - a t l)^N ≤ η := by linarith [failure_mass ht hl N]
  have h := Real.log_le_log (by positivity) hy
  have he : (1 - a t l)⁻¹ = 1+1/u := by
    have ha : 0 < 2^(width t l+3:ℕ) - (1:ℝ) := hu
    rw [← mul_eq_one_iff_inv_eq₀ hx.ne']
    unfold a u
    field_simp
    <;> ring
  rw [Real.log_pow] at h
  have hz := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv,he] at hz
  rw [one_div,Real.log_inv]
  change u * -Real.log η ≤ _
  rw [mul_comm,← le_div_iff₀ hu]
  have hq := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg N)
  rw [div_eq_mul_one_div (N:ℝ)]
  linarith

#print axioms failure_mass
#print axioms exponential
end Dictionary.Rare
