module

public import StructureCompetition.BinaryForms.ChebChain

/-! Exact normal form with one distinguished critical line, obtained by contact alternation and a common endpoint. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {a b s u : ℝ}

theorem step_lt_pi (hd : 3≤d) : step d<π := by
  have hv : (1:ℝ)<d := by exact_mod_cast (by omega : 1<d)
  linarith only [mul_lt_mul_of_pos_right hv (step_positive (by omega : 0<d)),
    turns (by omega : 0<d)]

theorem choose_cheb_parameter (hd : 3≤d) (hu : |u|<1) :
    ∃ b : ℝ, cos (step d)<b ∧ b<1 ∧ cos (d*arccos b)=u := by
  let t := arccos u/d
  have hd' : 0<(d:ℝ) := by positivity
  have ht : 0<t := div_pos (arccos_pos.mpr (abs_lt.mp hu).2) hd'
  have hs : t<step d := div_lt_div_of_pos_right (arccos_lt_pi.mpr (abs_lt.mp hu).1) hd'
  have hp := hs.trans (step_lt_pi hd)
  refine ⟨cos t,cos_lt_cos_of_nonneg_of_le_pi ht.le (step_lt_pi hd).le hs,
    (cos_lt_cos_of_nonneg_of_le_pi le_rfl hp.le ht).trans_eq cos_zero,?_⟩
  rw [arccos_cos ht.le hp.le,show (d:ℝ)*t=arccos u from mul_div_cancel₀ _ hd'.ne',
    cos_arccos (abs_lt.mp hu).1.le (abs_lt.mp hu).2.le]

theorem ArcChain.cheb_eq (h : ArcChain d P (s-π) S) (hd : 3≤d) (hc : S.card+1=d)
    (hs : S.Nonempty) (ha : |a|=1) (hb : cos (step d)<b) (hu : b≤1)
    (hl : traceForm d P (S.max' hs)= -a) (he : traceForm d P s=a*cos (d*arccos b)) :
    P=a • cheb d b s := by
  have hc' := cheb_card hd hb s
  have ht : (chebSites d b s).Nonempty := Finset.card_pos.mp (by omega)
  refine h.rigid (cheb_chain hd hb hu ha s) hs ht hc hc' ?_ ?_
  · have hv : |b|≤1 := (abs_of_pos ((cos_step_pos hd).trans hb)).trans_le hu
    rw [sub_add_cancel,he,trace_scale,cheb_trace d hv,sub_self,cos_zero,mul_one]
  rw [hl,trace_scale,cheb_last hd hb ht,mul_neg_one]

theorem ArcChain.inactive (h : ArcChain d P (s-π) S) (hd : 3≤d) (hc : S.card+1=d)
    (he : |traceForm d P s|<1) :
    ∃ a b : ℝ, |a|=1 ∧ cos (step d)<b ∧ b<1 ∧ P=a • cheb d b s := by
  have hs := Finset.card_pos.mp (show 0<S.card by omega)
  let a := -traceForm d P (S.max' hs)
  have ha : |a|=1 := by unfold a;rw [abs_neg];exact h.active _ (S.max'_mem hs)
  have hv : |a*traceForm d P s|<1 := by rw [abs_mul,ha,one_mul];exact he
  obtain ⟨b,hb,hu,ht⟩ := choose_cheb_parameter hd hv
  refine ⟨a,b,ha,hb,hu,h.cheb_eq hd hc hs ha hb hu.le (by simp [a]) ?_⟩
  rw [ht,←mul_assoc,←sq,signed_square ha,one_mul]

end
end StructureCompetition.BinaryForms
