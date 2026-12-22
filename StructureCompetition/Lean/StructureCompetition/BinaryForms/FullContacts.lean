module

public import StructureCompetition.BinaryForms.ChebRigid

/-! The saturated case and the one-inactive-direction normal form without local optimality or a balance assumption. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {s : ℝ}

theorem cheb_top (d : ℕ) (s : ℝ) : cheb d 1 s=wave d (-(d:ℝ)*s) := by
  refine trace_ext (cheb_form _ _ _) (wave_form _ _) (fun t _ => ?_)
  rw [cheb_cos _ _ _ _ (t-s) (one_mul _),wave_trace]
  congr 1
  ring

theorem ArcChain.full (h : ArcChain d P (s-π) S) (hd : 3≤d) (hc : S.card+1=d)
    (hn : Nonconstant d P) (he : Active d P s) : Harmonic d P := by
  have hs := Finset.card_pos.mp (show 0<S.card by omega)
  have ht := h.last_opposite hn hc hs (by rw [sub_add_cancel];exact he)
  rw [sub_add_cancel] at ht
  have hb : cos (step d)<1 := (cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (step_lt_pi hd).le (step_positive (by omega : 0<d))).trans_eq cos_zero
  have hh := h.cheb_eq hd hc hs he hb le_rfl ht (by rw [arccos_one,mul_zero,cos_zero,mul_one])
  rw [cheb_top] at hh
  exact wave_of_frequency h.form he (fun x => by
    conv_lhs => rw [hh,trace_scale,wave_trace]
    rw [show -(d:ℝ)*s+d*x=d*(x-s) by ring])

theorem saturated_harmonic (hd : 3≤d) (hp : Form d P) (hf : Feasible d P)
    (hn : Nonconstant d P) (hc : (contacts d P).ncard=d) : Harmonic d P := by
  have hpos : 0<(contacts d P).ncard := by omega
  obtain ⟨s,hs⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  obtain ⟨S,h,he⟩ := chain_at hp hf hn (contacts_critical hp hf hs)
    ((Set.ncard_sdiff_singleton_add_one hs (contact_count hp hf hn).1).trans hc)
  exact h.full hd he hn hs.2

theorem one_inactive_normal (hd : 3≤d) (hp : Form d P) (hf : Feasible d P)
    (hn : Nonconstant d P) (hg : (critical d P).ncard=d) (hc : (contacts d P).ncard+1=d) :
    ∃ s∈critical d P, |traceForm d P s|<1 ∧
      ∃ a b : ℝ, |a|=1 ∧ cos (π/d)<b ∧ b<1 ∧ P=a • cheb d b s := by
  obtain ⟨s,hs,he,S,h,hc'⟩ := single_inactive hp hf hn hg hc
  exact ⟨s,hs,he,h.inactive hd hc' he⟩

end
end StructureCompetition.BinaryForms
