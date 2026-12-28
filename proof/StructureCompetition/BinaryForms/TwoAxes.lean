module

public import StructureCompetition.BinaryForms.Stationary

/-! Perpendicular unit powers and the strict spectral slack away from their axes. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {w : ℝ → ℝ} {s t x a b : ℝ}

theorem axes_pythagoras (ho : cos (s-t)=0) (x : ℝ) :
    cos (x-s)^2+cos (x-t)^2=1 := by
  have he : cos (x-t) = -sin (x-s)*sin (s-t) := by
    conv_lhs => rw [show x-t=(x-s)+(s-t) by ring,cos_add,ho,mul_zero,zero_sub,←neg_mul]
  have hh := cos_sq_add_sin_sq (s-t)
  rw [ho] at hh
  rw [he,mul_pow,neg_sq,show sin (s-t)^2=1 by linarith only [hh],mul_one,cos_sq_add_sin_sq]

theorem axes_abs (ho : cos (s-t)=0) (x : ℝ) :
    |cos (x-s)|^2+|cos (x-t)|^2=1 := by rw [sq_abs,sq_abs,axes_pythagoras ho]

theorem circle_power_le (hd : 2≤d) (u : ℝ) : |cos u|^d≤|cos u|^2 :=
  pow_le_pow_of_le_one (abs_nonneg _) (abs_cos_le_one _) hd

theorem circle_power_lt (hd : 3≤d) (hu : 0 < |cos x|) (hl : |cos x|<1) :
    |cos x|^d < |cos x|^2 := by
  refine lt_of_le_of_lt (pow_le_pow_of_le_one hu.le hl.le hd) ?_
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos hu _) hl

theorem distinct_cos_lt (hs : s∈period) (ht : t∈period) (hne : s≠t) : |cos (t-s)|<1 := by
  apply (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  linarith only [sq_pos_of_ne_zero (arc_nonzero hs ht hne),cos_sq_add_sin_sq (t-s)]

def twoAxes (d : ℕ) (s t a b : ℝ) := a • axis d s + b • axis d t

theorem axes_form (d : ℕ) (s t a b : ℝ) : Form d (twoAxes d s t a b) :=
  ((axis_form _ _).scale _).add ((axis_form _ _).scale _)

theorem axes_trace (d : ℕ) (s t a b x : ℝ) :
    traceForm d (twoAxes d s t a b) x=a*cos (x-s)^d+b*cos (x-t)^d := by
  rw [twoAxes,trace_add,trace_scale,trace_scale,axis_value,axis_value]

theorem axes_bound (ha : |a|=1) (hb : |b|=1) (d : ℕ) (s t x : ℝ) :
    |traceForm d (twoAxes d s t a b) x|≤|cos (x-s)|^d+|cos (x-t)|^d := by
  rw [axes_trace]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,ha,hb,one_mul,one_mul,abs_pow,abs_pow]

theorem axes_feasible (hd : 2≤d) (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1) :
    Feasible d (twoAxes d s t a b) := by
  refine (spectral_le_iff _ _ _).mpr fun x => (axes_bound ha hb d s t x).trans ?_
  exact (add_le_add (circle_power_le hd _) (circle_power_le hd _)).trans_eq (axes_abs ho x)

theorem axes_slack (hd : 3≤d) (ho : cos (s-t)=0) (ha : |a|=1) (hb : |b|=1)
    (hs : s∈period) (ht : t∈period) (hx : x∈period) (hn : s≠x) (hn' : t≠x) :
    |traceForm d (twoAxes d s t a b) x|<1 := by
  have h₀ : 0 < |cos (x-s)| := by
    have hk := distinct_cos_lt ht hx hn'
    have h := (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mpr hk
    exact lt_of_le_of_ne (abs_nonneg _) fun hz => by
      have hv := axes_abs ho x
      rw [←hz] at hv
      linarith only [hv,h]
  refine (axes_bound ha hb d s t x).trans_lt ?_
  exact (add_lt_add_of_lt_of_le (circle_power_lt hd h₀ (distinct_cos_lt hs hx hn))
    (circle_power_le (by omega : 2≤d) _)).trans_eq (axes_abs ho x)

theorem axes_values (hd : 0<d) (ho : cos (s-t)=0) (a b : ℝ) :
    traceForm d (twoAxes d s t a b) s=a ∧ traceForm d (twoAxes d s t a b) t=b := by
  have he := (cosine_rev t s).trans ho
  simp [axes_trace,ho,he,zero_pow hd.ne']

end
end StructureCompetition.BinaryForms
