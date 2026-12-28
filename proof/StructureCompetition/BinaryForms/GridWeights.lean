module

public import StructureCompetition.BinaryForms.GridOrbit

/-! Coinciding signed values determine a form in the span of its supported powers, hence all balance weights. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {P Q : ℝ[X]} {b e a : ℝ} {S : Finset ℝ} {w v : ℝ → ℝ}

theorem Support.signed (h : Support d P S w) (ha : |a|=1) : Support d (a • P) S w := by
  rcases eq_or_eq_neg_of_abs_eq ha with rfl|rfl
  · rwa [one_smul]
  rw [neg_one_smul]
  exact h.neg

theorem Support.reduction (h : Support d P S w)
    (he : ∀ x∈S, traceForm d Q x=traceForm d P x) :
    pair d P (P-Q)=0 := by
  rw [h.pairing]
  exact Finset.sum_eq_zero (fun x hx => by rw [trace_sub,he _ hx,sub_self,mul_zero])

theorem Support.agree (h : Support d P S w) (g : Support d Q S v)
    (he : ∀ x∈S, traceForm d Q x=traceForm d P x) : P=Q := by
  have hp := h.reduction he
  have hq := g.reduction (fun x hx => (he x hx).symm)
  rw [pair_sub_right] at hp hq
  apply sub_eq_zero.mp
  apply (energy_zero_iff (h.form.sub g.form)).mp
  rw [energy,pair_sub,pair_sub_right,pair_sub_right]
  linarith only [hp,hq]

theorem Support.normal_form (h : Support d P S w) (hc : 3≤S.card) (hn : Nonconstant d P)
    (hp : Pattern d P S e) (hg : S.Nonempty) :
    P=traceForm d P (S.min' hg) • regular d S.card e (S.min' hg) ∧
      ∀ x∈S, w x=((S.card:ℝ)*criticalValue d S.card e)⁻¹ := by
  let s := S.min' hg
  let g := regular d S.card e s
  have hs := h.sign s (S.min'_mem hg)
  have hm := h.admissible hc hn hp
  have hv := h.grid hc hn hp hg
  have hk : Support d g S (fun _ => ((S.card:ℝ)*criticalValue d S.card e)⁻¹) := by
    have hl := regular_lift hm s
    rw [show sites S.card s=S from hv.symm] at hl
    exact ⟨hl.unit,fun x hx => ⟨h.location _ hx,hl.sign x hx⟩,hl.pos,hl.repr⟩
  have hh := hk.signed (a := traceForm d P s) hs
  have he : P=traceForm d P s • g := h.agree hh (by
    intro x hx
    have hx' : x∈sites S.card s := hv ▸ hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx'
    have ht := (h.nodes hc hn hp hg (Finset.mem_range.mp hj)).2
    rw [trace_scale,ht,show g=regular d S.card e s from rfl,regular_node hm,mul_comm])
  refine ⟨he,?_⟩
  rw [←he] at hh
  exact (h.unique hh hn).2

theorem signed_contacts (d : ℕ) (P : ℝ[X]) (ha : |a|=1) :
    contacts d (a • P)=contacts d P := by
  ext x
  simp only [contacts,Set.mem_ofPred_eq,Active,trace_scale,abs_mul,ha,one_mul]

theorem Support.grid_complete (h : Support d P S w) (hc : 3≤S.card) (hn : Nonconstant d P)
    (hp : Pattern d P S e) : contacts d P=(S : Set ℝ) := by
  have hg := h.nonempty
  have he := (h.normal_form hc hn hp hg).1
  have hm := h.admissible hc hn hp
  have ha : |traceForm d P (S.min' hg)|=1 := h.sign _ (S.min'_mem hg)
  have hv : (contacts d P).ncard=S.card := by
    conv_lhs => rw [he,signed_contacts _ _ ha,regular_contact_count hm]
  symm
  apply Set.eq_of_subset_of_ncard_le (fun x hx => h.active x hx) _
    (contact_count h.form h.unit.le hn).1
  rw [Set.ncard_coe_finset,hv]

end
end StructureCompetition.BinaryForms
