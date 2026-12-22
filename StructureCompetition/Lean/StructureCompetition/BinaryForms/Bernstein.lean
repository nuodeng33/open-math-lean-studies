module

public import StructureCompetition.BinaryForms.BernsteinGrid

/-! The refined Bernstein inequality for each feasible binary form, proved by counting the double root at a tangency. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {a b s u : ℝ}

theorem double_match (hp : Form d P) (hq : Form d Q)
    (he : traceForm d P s=traceForm d Q s)
    (hv : traceForm d (rotor d P) s=traceForm d (rotor d Q) s) :
    Vanishes (traceForm d (P-Q)) s 2 := by
  have hh := (trace_derivative hp s).sub (trace_derivative hq s)
  rw [hv,sub_self] at hh
  refine ⟨by rw [trace_sub,he,sub_self],?_,trivial⟩
  rw [show traceForm d (P-Q)=traceForm d P-traceForm d Q from funext (trace_sub _ _ _),hh.deriv]

theorem wave_no_match (hd : 0<d) (hp : Form d P) (hf : Feasible d P)
    (hs : ∀ t∈sites d s, t∈Ioo b (b+π))
    (hg : ∀ t∈sites d s, 1 < |traceForm d (a • wave d u) t|)
    (hv : Vanishes (traceForm d (a • wave d u-P)) (b+π) 2) : False := by
  let V := a • wave d u
  have hne (t) (ht : t∈sites d s) : traceForm d (V-P) t≠0 := by
    rw [trace_sub]
    exact sub_ne_zero.mpr (fun he => (hg t ht).not_ge
      ((congrArg abs he).trans_le ((trace_le _ _ _).trans hf)))
  have hm := additional_double (trace_continuous d (V-P)) hs
    (a := traceForm d V) (fun t ht _ => by
      rw [trace_sub,mul_sub,←sq,←sq_abs,sub_pos]
      have hl : 1 < |traceForm d V t| := hg t ht
      exact (le_abs_self _).trans_lt (by
        rw [abs_mul,sq]
        exact mul_lt_mul_of_pos_left (((trace_le _ _ _).trans hf).trans_lt hl)
          (zero_lt_one.trans hl))) (fun t ht he => (hne t ht he).elim) hv
  have he : changes (sites d s) (traceForm d V)=gaps (sites d s) := by
    ext g
    rw [change_mem,gap_mem,and_iff_left_of_imp]
    intro h
    have hn : traceForm d V g.1≠0 := abs_pos.mp (zero_lt_one.trans (hg _ h.left))
    rw [node_gap hd h,wave_changes hd,mul_neg,←sq,neg_lt_zero]
    exact sq_pos_of_ne_zero hn
  have hnp : V≠P := by
    intro eq
    have hi : 1 < |traceForm d V (node d s 0)| := hg _ (node_mem hd s)
    rw [eq] at hi
    exact hi.not_ge ((trace_le _ _ _).trans hf)
  rw [he,gap_card,sites_card hd] at hm
  have hh := hm.degree (((wave_form _ _).scale _).sub hp) (sub_ne_zero.mpr hnp)
  omega

theorem bernstein (hd : 0<d) (hp : Form d P) (hf : Feasible d P) (t : ℝ) :
    traceForm d P t^2+(traceForm d (rotor d P) t/d)^2≤1 := by
  by_contra! hv
  obtain ⟨a,u,ha,hu,h₁,h₂⟩ := large_phase ((trace_le d P t).trans hf) hv
  obtain ⟨s,hs,hg⟩ := large_grid hd hu ha t
  refine wave_no_match hd hp hf (b := t-π) (by rw [sub_add_cancel];exact hs) hg ?_
  rw [sub_add_cancel]
  apply double_match ((wave_form d _).scale _) hp
  · rw [trace_scale,wave_trace,sub_add_cancel,h₁]
  rw [scaled_derivative (wave_form _ _),wave_derivative,sub_add_cancel]
  have hh := (eq_div_iff (Nat.cast_ne_zero.mpr hd.ne')).mp h₂
  linarith only [hh]

end
end StructureCompetition.BinaryForms
