module

public import StructureCompetition.BinaryForms.Anchors

/-! A double zero at a cancelled site exceeds the cyclic sign budget of the remaining power expansion. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {b : ℝ} {S : Finset ℝ} {f a : ℝ → ℝ}

theorem additional_double (hf : Continuous f) (hs : ∀ x∈S, x∈Ioo b (b+π))
    (h : ∀ s∈S, f s≠0 → 0<a s*f s)
    (hz : ∀ s∈S, f s=0 → Vanishes f s 2)
    (hq : Vanishes f (b+π) 2) :
    RootMass f ((changes S a).card+2) := by
  obtain ⟨T,hd,ht,hu⟩ := anchor_roots hf h
  have loc (t) (h' : t∈T) : t∈Ioo b (b+π) := by
    obtain ⟨u,hu,he⟩ := (hu t h').2
    have g := (change_mem.mp (Finset.mem_filter.mp hu).1).1
    exact ⟨(hs _ g.left).1.trans he.1,he.2.trans (hs _ g.right).2⟩
  have hne : b+π∉zeroSites S f := fun e => (hs _ (Finset.mem_filter.mp e).1).2.false
  refine root_union (S := insert (b+π) (zeroSites S f)) (w := fun _ => 2)
    (T := T) (a := b) ?_ ?_ ?_ ?_ ?_
  · intro t he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact ⟨by linarith only [pi_pos],le_rfl⟩
    exact Ioo_subset_Ioc_self (hs t (Finset.mem_filter.mp he).1)
  · intro t he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact hq
    exact hz _ (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
  · exact fun t hx => ⟨Ioo_subset_Ioc_self (loc _ hx),(hu t hx).1⟩
  · intro u h₁ h₂ t he
    have hv : t∈T := h₁ he
    rcases Finset.mem_insert.mp (h₂ he) with rfl|hg
    · exact ((loc _ hv).2.false).elim
    exact (Finset.disjoint_left.mp hd hv (Finset.mem_filter.mp hg).1).elim
  have hg := charge_sites S a f
  rw [Finset.sum_const,Finset.card_insert_of_notMem hne,smul_eq_mul,ht]
  omega

theorem cancelled_power (hs : ∀ x∈S, x∈Ioo b (b+π)) (hcard : 1<S.card)
    (ha : ∀ x∈S, a x≠0) {P : ℝ[X]} (he : P=mixture d S a)
    (h : ∀ s∈S, traceForm d P s≠0 → 0<a s*traceForm d P s)
    (hz : ∀ s∈S, traceForm d P s=0 → Vanishes (traceForm d P) s 2)
    (hq : Vanishes (traceForm d P) (b+π) 2) : P=0 := by
  subst P
  by_contra hn
  have hm := additional_double (trace_continuous d _) hs h hz hq
  have hl := sign_variation hcard (fun x hx => Ioo_subset_Ioc_self (hs _ hx)) ha hn hm
  rw [variations_eq _ _ (Finset.card_pos.mp (by omega : 0<S.card))] at hl
  split at hl <;> omega

end
end StructureCompetition.BinaryForms
