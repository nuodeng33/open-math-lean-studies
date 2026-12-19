module

public import Occupancy
public import Quantize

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

variable {B g r : ℝ} {W : Dict E m}

def radius (lam B g : ℝ) := min 1 (min (((2 : ℕ) : ℝ)*lam/B) (g*lam/(((12 : ℕ) : ℝ)*B^3)))

def clipped (lam B : ℝ) (U : Dict E m) (y : E) :=
  if B < ‖y‖ then 0 else loss lam y U

def avg (f : E → ℝ) (X : Fin N → E) := (∑ i, f (X i)) / N

theorem radius_pos (hl : 0 < lam) (hB : 0 < B) (hg : 0 < g) :
    0 < radius lam B g := by
  unfold radius
  positivity

theorem clipped_meas (hl : 0 < lam) (B : ℝ) (U : Dict E m) :
    Measurable (clipped lam B U) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    measurable_const (loss_datum U hl).measurable

omit [MeasurableSpace E] [BorelSpace E] in
theorem clipped_bounds (hl : 0 < lam) (y : E) (B : ℝ) (U : Dict E m) :
    clipped lam B U y ∈ Icc 0 (B^2/2) := by
  unfold clipped
  split
  · exact ⟨le_rfl,by positivity⟩
  next h =>
    exact ⟨loss_nonneg hl,(loss_le_zero hl).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp h) 2)
        (by norm_num))⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem clip_side (hl : 0 < lam) (y : E) (B : ℝ) (U : Dict E m) :
    clipped lam B U y ≤ loss lam y U ∧ loss lam y U ≤ clipped lam B U y + tail B y := by
  unfold clipped tail
  split
  · exact ⟨loss_nonneg hl, by rw [zero_add]; exact loss_le_zero hl⟩
  exact ⟨le_rfl, by rw [add_zero]⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem clip_near (hl : 0 < lam) (hB : 0 < B) (hg : 0 < g) (y : E)
    (hd : dist U W ≤ radius lam B g) :
    clipped lam B W y ≤ clipped lam B U y + g/16 := by
  unfold clipped
  split
  · linarith
  next h =>
    let ρ := radius lam B g
    have hr : 0 < ρ := radius_pos hl hB hg
    have h1 : ρ ≤ 2*lam/B := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ρ ≤ g*lam/(12*B^3) := (min_le_right _ _).trans (min_le_right _ _)
    have hb1 := (le_div_iff₀ hB).mp h1
    have hb2 := (le_div_iff₀ (by positivity)).mp h2
    refine (variation hl (not_lt.mp h) hd).trans (add_le_add_right ?_ _)
    have hu : B^3*ρ/(2*lam) ≤ g/24 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hv : B^4*ρ^2/(8*lam^2) ≤ g/48 :=
      (div_le_iff₀ (by positivity)).mpr (by
        linarith [mul_le_mul_of_nonneg_left hb1 (show 0 ≤ ρ*B^3 by positivity),
          mul_le_mul_of_nonneg_left hb2 hl.le])
    change B^3*ρ/(2*lam) + B^4*ρ^2/(8*lam^2) ≤ g/16
    linarith

theorem clipped_loss (hl : 0 < lam) (hB : 0 < B) (hg : 0 < g) (y : E)
    (hd : dist U W ≤ radius lam B g) :
    |loss lam y U - clipped lam B W y| ≤ g/16 + tail B y := by
  have ht : 0 ≤ tail B y := by unfold tail; split <;> positivity
  rw [abs_le]
  constructor
  · linarith [(clip_side hl y B U).1,clip_near hl hB hg y hd]
  linarith [(clip_side hl y B U).2,
    clip_near (U := W) (W := U) hl hB hg y (by rwa [dist_comm])]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem avg_cmp (hn : 0 < N) (X : Fin N → E) (f h T : E → ℝ)
    (t : ℝ) (hh : ∀ y, |f y - h y| ≤ t + T y) :
    |avg f X - avg h X| ≤ t + avg T X := by
  have hN : 0 < (N:ℝ) := by positivity
  unfold avg
  rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hN,div_le_iff₀ hN]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hh (X i))).trans_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    add_mul,div_mul_cancel₀ _ hN.ne',mul_comm]

variable [IsProbabilityMeasure μ]

theorem integral_cmp (hl : 0 < lam) (hB : 0 < B) (hg : 0 < g) (hm : Moment μ)
    (hd : dist U W ≤ radius lam B g) :
    |objective lam μ U - ∫ y, clipped lam B W y ∂μ| ≤ g/16 + ∫ y, tail B y ∂μ := by
  have hw := Integrable.of_mem_Icc 0 (B^2/2) (clipped_meas hl B W).aemeasurable
    (μ := μ) (Eventually.of_forall fun y => clipped_bounds hl y B W)
  have ht := tail_integrable hm B
  have hu := integrable_loss hl hm U
  unfold objective
  rw [← integral_sub hu hw]
  refine (abs_integral_le_integral_abs).trans ((integral_mono (hu.sub hw).abs
    ((integrable_const _).add ht) (fun y => clipped_loss hl hB hg y hd)).trans_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ht,integral_const]
  simp

theorem uniform_of_good (hl : 0 < lam) (hB : 0 < B) (hg : 0 < g) (hm : Moment μ)
    (hn : 0 < N) (X : Fin N → E) {D : Finset (Dict E m)}
    (hD : ∀ U : Dict E m, ∃ W ∈ D, dist U W ≤ radius lam B g)
    (ht : (∫ y, tail B y ∂μ) ≤ g/64) (he : avg (tail B) X ≤ g/16)
    (hd : ∀ W ∈ D, |avg (clipped lam B W) X - ∫ y, clipped lam B W y ∂μ| ≤ g/8)
    (U : Dict E m) :
    |empirical lam X U - objective lam μ U| ≤ 21*g/64 := by
  obtain ⟨W,hw,hw'⟩ := hD U
  have h1 := avg_cmp hn X (fun y => loss lam y U) (clipped lam B W) (tail B)
    (g/16) (fun y => clipped_loss hl hB hg y hw')
  have h2 := integral_cmp hl hB hg hm hw'
  have h3 := hd W hw
  change |avg (fun y => loss lam y U) X - objective lam μ U| ≤ 21*g/64
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

#print axioms uniform_of_good
end Samples
end Dictionary
