module

public import StructureCompetition.IsolatedGaps.FinalCharge

/-! Actual unrestricted two-gate continuations require at most fifty-four generators before affine change. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {V W S : Reg} {p q f g Z : ℝ[X]}

theorem counted (hv : Prepared .six V)
    (hp : GateInput V p) (hq : GateInput V q)
    (hl : q.natDegree ≤ p.natDegree) (hn : p*q ∉ V)
    (hf : GateInput (augment V (p*q)) f) (hg : GateInput (augment V (p*q)) g)
    (ho : g.natDegree ≤ f.natDegree)
    (hz : Z ∈ augment (augment V (p*q)) (f*g)) (hd : Z.natDegree = 56) :
    ∃ s : Finset ℝ, Known s Z ∧ s.card ≤ 54 := by
  obtain ⟨e,s,he,hr,hs⟩ := six_cost hv
  let j := (rowRemainder D₀ e (p*q)).natDegree
  have hi : Entrance p.natDegree q.natDegree j := enter_first he hp hq hl hn
  have h64 : p.natDegree+q.natDegree ≠ 64 := by
    intro ha
    have h := (hp.monic.natDegree_mul hq.monic).trans ha
    exact no_overshoot hv hp.mem hq.mem h hf.mem hg.mem hz hd
  obtain ⟨t,ht,hk,hc⟩ := first_payment he hr hp hq (rfl : _ = j)
  obtain ⟨d,hv',hr'⟩ := record_new he (hr.mono ht) hn hk (rfl : _ = j)
  have hl' := exit_at hv' (entrance_bound hi h64).1 hf hg ho hz hd
  have hpay := payment_bound (history hi h64 hl')
  obtain ⟨u,hu,hb⟩ := last_cost hv' hr' hf hg hz
  exact ⟨u,hu,by omega⟩

lemma first_normal (hv : Prepared .six V) (h : Program V 1 W) (hs : Program W 1 S)
    (hz : Z ∈ S) (hd : Z.natDegree = 56) :
    ∃ p q, GateInput V p ∧ GateInput V q ∧ q.natDegree ≤ p.natDegree ∧
      p*q ∉ V ∧ W = augment V (p*q) := by
  obtain ⟨p,hp,q,hq,rfl⟩ := last_one h
  have hn : p*q ∉ V := by
    intro ha
    have he : augment V (p*q) = V := le_antisymm (augment_le le_rfl ha) le_sup_left
    rw [he] at hs
    obtain ⟨f,hf,g,hg,rfl⟩ := last_one hs
    exact no_first hv hf hg hz hd
  exact ordered_gate hv.one hp hq hn

theorem two_product_bound (hv : Prepared .six V) (h : Program V 1 W) (hs : Program W 1 S)
    (hz : Z ∈ S) (hd : Z.natDegree = 56) :
    ∃ s : Finset ℝ, Known s Z ∧ s.card ≤ 54 := by
  obtain ⟨p,q,hp,hq,hl,hn,rfl⟩ := first_normal hv h hs hz hd
  obtain ⟨f,hf,g,hg,rfl⟩ := last_one hs
  have hne : f*g ∉ augment V (p*q) :=
    fun he => no_first hv hp.mem hq.mem (augment_le le_rfl he hz) hd
  obtain ⟨a,b,ha,hb,ho,_,he⟩ := ordered_gate (old_mem hv.one) hf hg hne
  rw [he] at hz
  exact counted hv hp hq hl hn ha hb ho hz hd

theorem unrestricted_two (hv : Prepared .six V) (hs : Program V 2 S)
    (hz : Z ∈ S) (hd : Z.natDegree = 56) :
    ∃ s : Finset ℝ, Known s Z ∧ s.card ≤ 54 := by
  cases hs with
  | gate h hp hq => exact two_product_bound hv h (Program.start.gate hp hq) hz hd

end

end StructureCompetition.IsolatedGaps
