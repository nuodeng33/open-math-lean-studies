module

public import StructureCompetition.BinaryForms.Patterns

/-! Equal signs impose the factor-of-two support bound and yield a straight improvement at any nonconstant balance. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d n : ℕ} {P Q : ℝ[X]} {a : ℝ} {S : Finset ℝ} {w : ℝ → ℝ}

theorem shared_contacts (hp : Form d P) (fp : Feasible d P)
    (hq : Form d Q) (fq : Feasible d Q) (hn : P≠Q)
    (hc : ∀ x∈S, x∈contacts d P)
    (he : ∀ x∈S, traceForm d Q x=traceForm d P x) : 2*S.card≤d := by
  have order (x) (hx : x∈S) : Vanishes (traceForm d (P-Q)) x 2 := by
    have ha := (hc x hx).2
    have hb : Active d Q x := by rw [Active,he _ hx];exact ha
    have hd := (trace_derivative hp x).sub (trace_derivative hq x)
    rw [contact_stationary hp fp ha,contact_stationary hq fq hb,sub_zero] at hd
    have eq : traceForm d (P-Q)=traceForm d P-traceForm d Q := funext (trace_sub _ _ _)
    exact ⟨by rw [trace_sub,he _ hx,sub_self],by rw [eq,hd.deriv],trivial⟩
  have loc : ∀ x∈S, x∈Ioc (-(π/2)) (-(π/2)+π) := by
    rw [←period_chart]
    exact fun x hx => (hc x hx).1
  have hm := RootMass.of_orders (w := fun _ => 2) loc order le_rfl
  simpa only [Finset.sum_const,smul_eq_mul,mul_comm] using
    hm.degree (hp.sub hq) (sub_ne_zero.mpr hn)

theorem Support.equal_signs (h : Support (2*n) P S w) (hn : Nonconstant (2*n) P)
    (ha : |a|=1) (hs : ∀ x∈S, traceForm (2*n) P x=a) :
    2*S.card≤2*n ∧ ¬LocalMaximum (2*n) P := by
  let I := a • radial n
  have hi : Form (2*n) I := (radial_form _).scale _
  have si : Feasible (2*n) I := by
    unfold I
    rw [Feasible,spectral_scale,ha,radial_spectral,one_mul]
  have vi (x) : traceForm (2*n) I x=a := by
    unfold I
    rw [trace_scale,radial_trace,mul_one]
  have ne : P≠I := by
    intro eq
    obtain ⟨x,y,hxy⟩ := hn
    exact hxy (by rw [eq,vi,vi])
  refine ⟨shared_contacts h.form h.unit.le hi si ne h.active
    (fun x hx => (vi x).trans (hs x hx).symm),fun hm => ?_⟩
  have hq := h.form.sub hi
  have he : pair (2*n) P (P-I)=0 := by
    rw [h.pairing]
    exact Finset.sum_eq_zero (fun x hx => by rw [trace_sub,vi,hs x hx,sub_self,mul_zero])
  have hv (x : ℝ) : 0≤a*traceForm (2*n) P x := by
    conv_rhs => rw [h.repr,mixture_value,Finset.mul_sum]
    refine Finset.sum_nonneg (fun t ht => ?_)
    rw [hs t ht,show a*(w t*a*cos (x-t)^(2*n))=a^2*w t*cos (x-t)^(2*n) by ring]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (h.pos _ ht).le) ((even_two_mul n).pow_nonneg _)
  apply hm.no_ray hq (sub_ne_zero.mpr ne) he.ge
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with z hz
  refine (spectral_le_iff _ _ _).mpr (fun x => ?_)
  rw [←one_mul |traceForm _ _ _|,←ha,←abs_mul,trace_add,trace_scale,trace_sub,vi,ha]
  have ub : a*traceForm (2*n) P x≤1 := by
    apply (le_abs_self _).trans
    rw [abs_mul,ha,one_mul]
    exact (trace_le _ _ _).trans h.unit.le
  apply abs_le.mpr
  constructor
  · linarith only [hv x,hz.2,mul_nonneg hz.1.le (hv x),
      congrArg (fun u : ℝ => z*u) (signed_square ha)]
  linarith only [ub,mul_le_mul_of_nonneg_left ub hz.1.le,
    congrArg (fun u : ℝ => z*u) (signed_square ha)]

end
end StructureCompetition.BinaryForms
