module

public import StructureCompetition.SharedReadout.Weak

/-!
# Equal-mass angular cells for a positive measurable weight

A refinement of the upper argument in SHARED-READOUT.md §2.
The cumulative mass is continuous even if the weight is not.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Real Set MeasureTheory
noncomputable section

def locallyIntegrableWeight (g : ℝ → ℝ) : Prop :=
  ∀ x y, IntervalIntegrable g volume x y

variable {g : ℝ → ℝ} {δ : ℝ}

lemma integral_gap (hi : locallyIntegrableWeight g) (x y : ℝ) :
    mass g y - mass g x = ∫ t in x..y, g t :=
  intervalIntegral.integral_interval_sub_left (hi 0 y) (hi 0 x)

lemma integral_constant_lower {x y : ℝ} (hxy : x ≤ y)
    (hi : locallyIntegrableWeight g) (h : ∀ t ∈ Icc x y, δ ≤ g t) :
    δ * (y-x) ≤ mass g y - mass g x := by
  rw [integral_gap hi]
  have h' := intervalIntegral.integral_mono_on hxy
    (continuous_const.intervalIntegrable x y) (hi x y) h
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at h'

lemma mass_strict (hi : locallyIntegrableWeight g) (hδ : 0 < δ) (h : ∀ t, δ ≤ g t) :
    StrictMono (mass g) := by
  intro x y hxy
  exact sub_pos.mp ((mul_pos hδ (sub_pos.mpr hxy)).trans_le
    (integral_constant_lower hxy.le hi fun t _ => h t))

theorem mass_cells (hi : locallyIntegrableWeight g) (hδ : 0 < δ) (h : ∀ t, δ ≤ g t)
    {k : ℕ} (hk : 0 < k) :
    ∃ x y : Fin k → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ y i ∧ y i ≤ π ∧
      mass g (y i) - mass g (x i) = mass g π / k) ∧
      ∀ t ∈ Icc (0:ℝ) π, ∃ i, t ∈ Icc (x i) (y i) := by
  let r := mass g π / k
  have hm := mass_strict hi hδ h
  have hc : Continuous (mass g) := intervalIntegral.continuous_primitive hi 0
  have hp : 0 < mass g π := (mass_zero g).symm.trans_lt (hm pi_pos)
  have hr : 0 < r := by unfold r; positivity
  have he : (k:ℝ) * r = mass g π := by
    unfold r
    field_simp
  have ht (j : ℕ) (hj : j ≤ k) :
      ∃ z ∈ Icc (0:ℝ) π, mass g z = j*r := by
    apply intermediate_value_Icc pi_pos.le hc.continuousOn
    rw [mass_zero]
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hr.le,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hr.le).trans_eq he⟩
  choose x hx he₁ using fun i : Fin k => ht i.val i.isLt.le
  choose y hy he₂ using fun i : Fin k => ht (i.val+1) i.isLt
  refine ⟨x,y,fun i => ⟨(hx i).1,?_,(hy i).2,?_⟩,?_⟩
  · rw [← hm.le_iff_le,he₁,he₂]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) hr.le
  · rw [he₁,he₂,Nat.cast_add,Nat.cast_one]
    change _ = r
    ring
  intro t ht'
  have hu : mass g t ∈ Icc (0:ℝ) (0 + 2*(k:ℝ)*(r/2)) := by
    rw [show 0 + 2*(k:ℝ)*(r/2) = mass g π from by linarith]
    exact ⟨(mass_zero g).symm.trans_le (hm.monotone ht'.1),hm.monotone ht'.2⟩
  obtain ⟨i,hi'⟩ := midpoint_mesh hk hu
  rw [midpointNode,abs_le] at hi'
  refine ⟨i,?_⟩
  refine ⟨hm.le_iff_le.mp ?_,hm.le_iff_le.mp ?_⟩
  · rw [he₁]; linarith
  · rw [he₂,Nat.cast_add,Nat.cast_one]; linarith

theorem density_locally_integrable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (F : SharedFamily E) :
    locallyIntegrableWeight (density F) := by
  intro x y
  rw [intervalIntegrable_iff]
  have h : IntegrableOn (fun _ => (1:ℝ)) (uIoc x y) := integrableOn_const measure_Ioc_lt_top.ne
  refine h.mono' (density_measurable F).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro t
  rw [Real.norm_eq_abs,abs_of_pos (density_pos F t)]
  exact density_le_one F t

end
end StructureCompetition.SharedReadout
