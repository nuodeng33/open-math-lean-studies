module

public import StructureCompetition.BinaryForms.ArcChain

/-! Two alternating chains with equal signed terminal contacts and the same critical endpoint value determine one form. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {S T : Finset ℝ} {b x : ℝ}

theorem ArcChain.overrun (h : ArcChain d P b S) (k : ArcChain d Q b T)
    (hs : S.Nonempty) (hc : S.card+1=d) (he : traceForm d P (b+π)=traceForm d Q (b+π))
    (hx : x∈Ioo (S.max' hs) (b+π))
    (hu : traceForm d (P-Q) x≠0 → traceForm d P (S.max' hs)*traceForm d (P-Q) x<0)
    (hz : traceForm d (P-Q) x=0 → Vanishes (traceForm d (P-Q)) x 2) :
    P=Q := by
  let a := fun t => if t=x then -traceForm d P (S.max' hs) else traceForm d P t
  have hl (t) (ht : t∈S) : t<x := (S.le_max' _ ht).trans_lt hx.1
  have hv (t) (ht : t∈S) : a t=traceForm d P t := ite_eq_right (hl _ ht).ne
  have ha : a x= -traceForm d P (S.max' hs) := ite_eq_left rfl
  have hg : changes S a=gaps S := by
    ext u
    rw [change_mem,gap_mem,and_iff_left_of_imp]
    intro g
    rw [hv _ g.left,hv _ g.right]
    exact h.alternate _ g
  have hm := additional_double (b := b) (S := insert x S) (a := a)
    (trace_continuous d (P-Q)) (by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact ⟨(h.location _ (S.max'_mem hs)).1.trans hx.1,hx.2⟩
      exact h.location _ ht) (by
      intro t ht hn
      rcases Finset.mem_insert.mp ht with rfl|ht
      · rw [ha,neg_mul,neg_pos]
        exact hu hn
      rw [hv _ ht]
      exact h.expected_sign k.feasible ht hn) (by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hz
      exact common_contact h.form k.form h.feasible k.feasible (h.active _ ht))
    (common_critical h.form k.form he h.critical k.critical)
  have hn : a (S.max' hs)*a x<0 := by
    rw [hv _ (S.max'_mem hs),ha,mul_neg,←sq,(h.active _ (S.max'_mem hs)).square]
    norm_num
  rw [change_last hs hl,ite_eq_left hn,hg,gap_card] at hm
  by_contra hne
  have hlim := hm.degree (h.form.sub k.form) (sub_ne_zero.mpr hne)
  have hp := Finset.card_pos.mpr hs
  omega

theorem ArcChain.earlier (h : ArcChain d P b S) (k : ArcChain d Q b T)
    (hs : S.Nonempty) (ht : T.Nonempty) (hc : S.card+1=d)
    (he : traceForm d P (b+π)=traceForm d Q (b+π))
    (hv : traceForm d P (S.max' hs)=traceForm d Q (T.max' ht)) (hl : S.max' hs<T.max' ht) :
    P=Q := by
  have ha := k.active _ (T.max'_mem ht)
  refine h.overrun k hs hc he ⟨hl,(k.location _ (T.max'_mem ht)).2⟩ ?_ ?_
  · intro hn
    rw [hv,trace_sub]
    rw [trace_sub] at hn
    have hz := signed_margin ha ((trace_le _ _ _).trans h.feasible)
      (sub_ne_zero.mpr (sub_ne_zero.mp hn).symm)
    linarith only [hz]
  intro hz
  have hu := sub_eq_zero.mp ((trace_sub d P Q _).symm.trans hz)
  exact common_contact h.form k.form h.feasible k.feasible (by rw [Active,hu];exact ha) hz

end
end StructureCompetition.BinaryForms
