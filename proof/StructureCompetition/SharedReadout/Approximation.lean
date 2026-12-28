module

public import StructureCompetition.SharedReadout.Mass
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous majorants and minorants of the angular density

Almost-everywhere continuity suffices for the upper approximation.
For the lower approximation we use exact incidence and compactness
alone. This gives the analytic form of the regularity requirement
in SHARED-READOUT.md §2, without a semialgebraic hypothesis.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Real Set MeasureTheory Filter Topology
noncomputable section

theorem weighted_mass_tendsto {g : ℕ → ℝ → ℝ} {a ψ : ℝ → ℝ}
    (hg : ∀ n, Continuous (g n)) (hp : Continuous ψ)
    (hu : ∀ n t, g n t ∈ Icc (0:ℝ) 1)
    (ht : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) π), Tendsto (fun n => g n t) atTop (𝓝 (a t))) :
    Tendsto (fun n => mass (fun t => g n t * ψ t) π) atTop
      (𝓝 (mass (fun t => a t * ψ t) π)) := by
  simp only [mass,intervalIntegral.integral_of_le pi_pos.le]
  have hi : IntegrableOn ψ (Ioc (0:ℝ) π) := hp.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine tendsto_integral_of_dominated_convergence (fun t => ‖ψ t‖)
    (fun n => ((hg n).mul hp).aestronglyMeasurable) hi.norm ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro t
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hu n t).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu n t).2
  · filter_upwards [ht] with t h
    exact h.mul tendsto_const_nhds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (F : SharedFamily E)

def regularDensity : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) π), ContinuousAt (density F) t

theorem regular_of_finite (h : {t ∈ Icc (0:ℝ) π | ¬ ContinuousAt (density F) t}.Finite) :
    regularDensity F := by
  rw [regularDensity,ae_restrict_iff' measurableSet_Ioc]
  have he := h.measure_zero volume
  apply ae_iff.mpr
  refine measure_mono_null ?_ he
  intro t ht
  change ¬(t ∈ Ioc (0:ℝ) π → ContinuousAt (density F) t) at ht
  push Not at ht
  exact ⟨Ioc_subset_Icc_self ht.1,ht.2⟩

def majorant (n : ℕ) (t : ℝ) : ℝ :=
  ⨆ u : ℝ, density F u - n * dist t u

lemma majorant_bound (n : ℕ) (t u : ℝ) :
    density F u - n * dist t u ≤ majorant F n t := by
  refine le_ciSup (f := fun x => density F x - (n:ℝ) * dist t x) ⟨1,?_⟩ u
  rintro _ ⟨v,rfl⟩
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) dist_nonneg)).trans (density_le_one _ _)

lemma majorant_ge (n : ℕ) (t : ℝ) : density F t ≤ majorant F n t := by
  simpa only [dist_self,mul_zero,sub_zero] using majorant_bound F n t t

lemma majorant_le (n : ℕ) (t : ℝ) : majorant F n t ≤ 1 := by
  apply ciSup_le
  intro u
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) dist_nonneg)).trans (density_le_one _ _)

theorem majorant_lipschitz (n : ℕ) : LipschitzWith n (majorant F n) := by
  have bound (t u : ℝ) : majorant F n t ≤ majorant F n u + n * dist t u := by
    apply ciSup_le
    intro w
    have ht := dist_triangle u t w
    rw [dist_comm u t] at ht
    linarith [majorant_bound F n u w,mul_le_mul_of_nonneg_left ht
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply LipschitzWith.of_dist_le_mul
  intro t u
  rw [Real.dist_eq,abs_le,NNReal.coe_natCast]
  have h := bound u t
  rw [dist_comm] at h
  constructor <;> linarith [bound t u]

theorem majorant_tendsto {t : ℝ} (h : ContinuousAt (density F) t) :
    Tendsto (fun n => majorant F n t) atTop (𝓝 (density F t)) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (majorant_ge F n t),?_⟩
  intro b hb
  obtain ⟨c,hc,hcb⟩ := exists_between hb
  obtain ⟨ε,he,hε⟩ := Metric.continuousAt_iff.mp h (c - density F t) (sub_pos.mpr hc)
  obtain ⟨m,hm⟩ := exists_nat_gt ((1-c)/ε)
  rw [div_lt_iff₀ he] at hm
  filter_upwards [eventually_ge_atTop m] with n hn
  refine lt_of_le_of_lt (ciSup_le ?_) hcb
  intro u
  rcases lt_or_ge (dist t u) ε with hu | hu
  · rw [dist_comm] at hu
    have h' := hε hu
    rw [Real.dist_eq,abs_lt] at h'
    linarith [(mul_nonneg (Nat.cast_nonneg n) dist_nonneg : 0 ≤ (n:ℝ) * dist t u)]
  · have h' := mul_le_mul (Nat.cast_le.mpr hn : (m:ℝ) ≤ n) hu he.le (Nat.cast_nonneg _)
    linarith [density_le_one F u]

theorem majorant_mass (h : regularDensity F) :
    Tendsto (fun n => mass (majorant F n) π) atTop (𝓝 (mass (density F) π)) := by
  have he : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) π),
      Tendsto (fun n => majorant F n t) atTop (𝓝 (density F t)) :=
    h.mono fun _ ht => majorant_tendsto F ht
  simpa only [mul_one] using (weighted_mass_tendsto
    (fun n => (majorant_lipschitz F n).continuous) (continuous_const (y := (1:ℝ)))
    (fun n t => ⟨(density_pos F t).le.trans (majorant_ge _ _ _),majorant_le _ _ _⟩) he)

theorem envelope_mass_weighted {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Tendsto (fun n => mass (fun t => envelope F n t * ψ t) π) atTop
      (𝓝 (mass (fun t => density F t * ψ t) π)) :=
  weighted_mass_tendsto (envelope_continuous F) hψ (fun n t =>
    ⟨(envelope_pos F n t).le,(envelope_le_density F n t).trans (density_le_one F t)⟩)
    (Eventually.of_forall (envelope_tendsto F))

theorem envelope_mass :
    Tendsto (fun n => mass (envelope F n) π) atTop (𝓝 (mass (density F) π)) := by
  simpa only [mul_one] using envelope_mass_weighted F (continuous_const (y := (1:ℝ)))

theorem density_mass_bound : width F.W F.A 1 * π ≤ mass (density F) π := by
  refine ge_of_tendsto (envelope_mass F) (Eventually.of_forall ?_)
  intro n
  obtain ⟨u,_,h⟩ := mass_mean (envelope_continuous F n) 0 π
  rw [mass_zero,sub_zero,sub_zero] at h
  exact (mul_le_mul_of_nonneg_right (envelope_lower F n u) pi_pos.le).trans_eq h.symm

theorem density_mass_pos : 0 < mass (density F) π :=
  (mul_pos F.pos pi_pos).trans_le (density_mass_bound F)

end
end StructureCompetition.SharedReadout
