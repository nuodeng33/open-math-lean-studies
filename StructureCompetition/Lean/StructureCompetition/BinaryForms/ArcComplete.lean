module

public import StructureCompetition.BinaryForms.FullContacts

/-! Recover the original projective critical and contact counts from an alternating chain and an inactive endpoint. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ}

theorem ArcChain.varies (h : ArcChain d P b S) (hc : S.Nonempty)
    (he : |traceForm d P (b+π)|<1) : Nonconstant d P := by
  obtain ⟨x,hx⟩ := hc
  exact ⟨b+π,x,fun eq => he.ne ((congrArg abs eq).trans (h.active x hx))⟩

theorem ArcChain.complete (h : ArcChain d P b S) (hc : S.card+1=d)
    (hn : Nonconstant d P) :
    BinaryForms.critical d P=(((insert (b+π) S).image (chart (-(π/2)))) : Set ℝ) := by
  let T := insert (b+π) S
  have loc (x) (hx : x∈T) : x∈Ioc b (b+π) := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨by linarith [pi_pos],le_rfl⟩
    exact Ioo_subset_Ioc_self (h.location _ hx)
  have hl : ∀ x∈T, traceForm d (rotor d P) x=0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact h.critical
    exact contact_stationary h.form h.feasible (h.active _ hx)
  have hf := direction_count h.form.rotor (rotor_ne_zero h.form hn)
  symm
  apply Set.eq_of_subset_of_ncard_le _ _ hf.1
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    refine ⟨by rw [period_chart];exact chart_mem _ _,?_⟩
    rw [←abs_eq_zero,trace_chart,hl x hx,abs_zero]
  rw [Set.ncard_coe_finset,Finset.card_image_of_injOn (chart_inj loc _),
    Finset.card_insert_of_notMem (fun z => (h.location _ z).2.false),hc]
  exact hf.2

theorem ArcChain.counts (h : ArcChain d P b S) (hc : S.card+1=d)
    (hs : S.Nonempty) (he : |traceForm d P (b+π)|<1) :
    spectral d P=1 ∧ Nonconstant d P ∧ (BinaryForms.critical d P).ncard=d ∧ (contacts d P).ncard+1=d := by
  have hn := h.varies hs he
  have hu := h.complete hc hn
  let c := -(π/2)
  have hi : chart c (b+π)∉contacts d P := by
    intro ha
    have hh := ha.2
    rw [Active,trace_chart] at hh
    exact he.ne hh
  have hmem (x) (hx : x∈S) : chart c x∈contacts d P := by
    refine ⟨by rw [period_chart];exact chart_mem _ _,?_⟩
    rw [Active,trace_chart]
    exact h.active _ hx
  have hv : contacts d P=(S.image (chart c) : Set ℝ) := by
    ext x
    constructor
    · intro hx
      have hg := contacts_critical h.form h.feasible hx
      rw [hu,Finset.image_insert] at hg
      exact (Finset.mem_insert.mp hg).resolve_left (fun eq => hi (eq ▸ hx))
    intro hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact hmem _ ht
  have ht : (contacts d P).ncard=S.card := by
    rw [hv,Set.ncard_coe_finset,Finset.card_image_of_injOn
      (chart_inj (fun x hx => Ioo_subset_Ioc_self (h.location x hx)) _)]
  obtain ⟨t,hx⟩ := hs
  refine ⟨le_antisymm h.feasible ((show |traceForm d P t|=1 from h.active t hx).symm.trans_le
    (trace_le _ _ _)),hn,?_,by rwa [ht]⟩
  rw [hu,Finset.image_insert,Finset.coe_insert,←hv,Set.ncard_insert_of_notMem hi
    (contact_count h.form h.feasible hn).1,ht,hc]

end
end StructureCompetition.BinaryForms
