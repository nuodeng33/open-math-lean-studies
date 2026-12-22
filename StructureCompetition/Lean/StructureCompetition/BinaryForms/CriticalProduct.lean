module

public import StructureCompetition.BinaryForms.SplitRotor

/-! Comparison of the extreme Laurent coefficient gives the exact normalization of the derivative product. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ}

theorem CriticalFrame.multiplier (h : CriticalFrame d P b S) :
    ∃ c : ℝ, c≠0 ∧ rotor d P=c • vanishAt S ∧ |c|=d*‖Polynomial.aeval Complex.I P‖ := by
  obtain ⟨c,hc⟩ := exact_split h.form.rotor h.size h.location
    (fun x hx => ((h.marks x).mp hx).2)
  refine ⟨c,fun e => rotor_ne_zero h.form h.varies (hc.trans (by rw [e,zero_smul])),hc,?_⟩
  have hv := congrArg (fun z : ℂ => ‖z‖) (imaginary_rotor d P)
  rwa [hc,map_smul,norm_smul,Real.norm_eq_abs,imaginary_vanishing,mul_one,
    norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_natCast] at hv

theorem CriticalFrame.top_positive (h : CriticalFrame d P b S) : 0<topAmplitude d P := by
  obtain ⟨c,hn,_,he⟩ := h.multiplier
  have hp := (abs_pos.mpr hn).trans_eq he
  exact div_pos (pos_of_mul_pos_right hp (Nat.cast_nonneg _)) (by positivity)

theorem CriticalFrame.product (h : CriticalFrame d P b S) (t : ℝ) :
    |traceForm d (rotor d P) t|=
      (d*topAmplitude d P/2)*∏ x∈S, 2*|sin (t-x)| := by
  have hv : 1≤d := h.size ▸ Finset.card_pos.mpr ⟨_,h.end_mem⟩
  obtain ⟨c,_,hc,he⟩ := h.multiplier
  have hg := vanish_value S t
  rw [h.size] at hg
  rw [hc,trace_scale,abs_mul,he,hg,Finset.abs_prod,Finset.prod_mul_distrib,
    Finset.prod_const,h.size,topAmplitude]
  rw [show (2:ℝ)^d=2^(d-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hv]]
  field_simp

end
end StructureCompetition.BinaryForms
