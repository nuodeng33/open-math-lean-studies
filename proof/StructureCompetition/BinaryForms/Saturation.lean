module

public import StructureCompetition.BinaryForms.Alternation

/-! After differentiation through an alternating support the remaining form is definite. Hence the support is full. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {S : Finset ℝ} {P : ℝ[X]} {w : ℝ → ℝ}

theorem Support.remaining_sign (h : Support d P S w) (hp : Pattern d P S (-1))
    {c : ℝ} (hc : c≠0) :
    ∃ e : ℝ, ∀ t∈S, 0<e*(-c*(w t*traceForm d P t)*deriv (kernelFactor S) t) := by
  apply uniform_sign (a := fun t => -c*(w t*traceForm d P t)*deriv (kernelFactor S) t) h.nonempty
  · exact fun x hx => mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc)
      (mul_ne_zero (h.pos _ hx).ne' (h.sign _ hx).ne)) (kernel_deriv_ne h.lift.loc hx)
  intro u hu
  have hneg := kernel_flip h.lift.loc (show Gap S (u.1,u.2) from hu)
  have hsign : traceForm d P u.1*traceForm d P u.2<0 := by
    rw [hp.step u hu,neg_one_mul,mul_neg,←sq,(h.sign _ hu.left).square]
    norm_num
  have hv := mul_pos (sq_pos_of_ne_zero hc)
    (mul_pos (mul_pos (h.pos _ hu.left) (h.pos _ hu.right)) (mul_pos_of_neg_of_neg hsign hneg))
  linarith only [hv]

theorem Support.full (h : Support d P S w) (hm : LocalMaximum d P) (hn : Nonconstant d P)
    (hd : 3≤d) : S.card=d := by
  obtain ⟨hc,hp,he,hs⟩ := h.alternating hd hm hn
  apply le_antisymm hs
  by_contra! ht
  have hv := hm.real_mass hn (by omega : 2≤d)
  rw [h.repr] at hv
  obtain ⟨t,hz⟩ := (hv.remaining hs).root (Nat.sub_pos_of_lt ht)
  have hc' : 0<(d.descFactorial S.card:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hs
  obtain ⟨e,hg⟩ := h.remaining_sign hp hc'.ne'
  have hh := even_definite (by omega : 1<S.card) h.lift.loc he
    (a := fun x => -(d.descFactorial S.card:ℝ)*(w x*traceForm d P x)*deriv (kernelFactor S) x)
    (c := e) hg t
  rw [hz,mul_zero] at hh
  exact lt_irrefl _ hh

theorem Support.all_contacts (h : Support d P S w) (hm : LocalMaximum d P)
    (hn : Nonconstant d P) (hd : 3≤d) : contacts d P=(S : Set ℝ) := by
  obtain ⟨hf,hu⟩ := contact_count h.form h.unit.le hn
  have he : S=hf.toFinset := Finset.eq_of_subset_of_card_le
    (fun t ht => hf.mem_toFinset.mpr (h.active t ht)) (by
      rw [h.full hm hn hd,←Set.ncard_eq_toFinset_card _ hf]
      exact hu)
  rw [he,hf.coe_toFinset]

theorem LocalMaximum.contact_count_eq (hm : LocalMaximum d P) (hn : Nonconstant d P)
    (hd : 3≤d) : (contacts d P).ncard=d := by
  obtain ⟨S,w,h⟩ := hm.balanced
  rw [h.all_contacts hm hn hd,Set.ncard_coe_finset,h.full hm hn hd]

theorem LocalMaximum.all_active (hm : LocalMaximum d P) (hn : Nonconstant d P)
    (hd : 3≤d) : contacts d P=critical d P := by
  have hf := (direction_count hm.1.rotor (rotor_ne_zero hm.1 hn)).1
  apply Set.eq_of_subset_of_ncard_le (contacts_critical hm.1 hm.2.1) _ hf
  rw [hm.contact_count_eq hn hd,hm.critical_count hn (by omega)]

end
end StructureCompetition.BinaryForms
