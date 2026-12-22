module

public import StructureCompetition.BinaryForms.ArcUnique

/-! The d−1 contacts and the marked critical endpoint exhaust the derivative zeros. Rolle forces all interior signs. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b x y : ℝ}

theorem critical_exhaustion (hp : Form d P) (hf : Feasible d P) (hn : Nonconstant d P)
    (hs : traceForm d (rotor d P) (b+π)=0)
    (hl : ∀ t∈S, t∈Ioo b (b+π)) (ha : ∀ t∈S, Active d P t) (hc : S.card+1=d)
    (hx : x∈Ioo b (b+π)) (he : traceForm d (rotor d P) x=0) : x∈S := by
  by_contra hx'
  let T := insert x (insert (b+π) S)
  have hT : T.card=d+1 := by
    unfold T
    rw [Finset.card_insert_of_notMem (by simp [hx.2.ne,hx']),
      Finset.card_insert_of_notMem (fun h => (hl _ h).2.false),hc]
  have hv (t) (ht : t∈T) : t∈Ioc b (b+π) ∧ traceForm d (rotor d P) t=0 := by
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact ⟨Ioo_subset_Ioc_self hx,he⟩
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact ⟨⟨by linarith [pi_pos],le_rfl⟩,hs⟩
    exact ⟨Ioo_subset_Ioc_self (hl _ ht),contact_stationary hp hf (ha _ ht)⟩
  have hm := RootMass.of_orders (S := T) (w := fun _ => 1) (f := traceForm d (rotor d P))
    (fun x ht => (hv x ht).1)
    (fun x ht => ⟨(hv x ht).2,trivial⟩) le_rfl
  have hu := hm.degree hp.rotor (rotor_ne_zero hp hn)
  simp [hT] at hu

theorem opposite_at_gap (hp : Form d P) (hx : Active d P x) (hy : Active d P y)
    (hxy : x<y) (hg : ∀ z∈Ioo x y, traceForm d (rotor d P) z≠0) :
    traceForm d P x*traceForm d P y<0 := by
  have hn : traceForm d P x≠traceForm d P y := by
    intro he
    obtain ⟨z,hz,he'⟩ := exists_deriv_eq_zero hxy (trace_continuous _ _).continuousOn he
    exact hg z hz ((trace_derivative hp z).deriv.symm.trans he')
  rcases hx.sign with h|h <;> rcases hy.sign with g|g <;> rw [h,g] at hn ⊢ <;> norm_num at *

theorem chain_of_contacts (hp : Form d P) (hf : Feasible d P) (hn : Nonconstant d P)
    (hs : traceForm d (rotor d P) (b+π)=0)
    (hl : ∀ t∈S, t∈Ioo b (b+π)) (ha : ∀ t∈S, Active d P t) (hc : S.card+1=d) :
    ArcChain d P b S := by
  refine ⟨hp,hf,hs,hl,ha,fun u g => opposite_at_gap hp (ha _ g.left) (ha _ g.right)
    g.lt (fun z hz he => g.outside hz ?_)⟩
  exact critical_exhaustion hp hf hn hs hl ha hc
    ⟨(hl _ g.left).1.trans hz.1,hz.2.trans (hl _ g.right).2⟩ he

theorem ArcChain.last_opposite (h : ArcChain d P b S) (hn : Nonconstant d P)
    (hc : S.card+1=d) (hs : S.Nonempty) (he : Active d P (b+π)) :
    traceForm d P (S.max' hs)= -traceForm d P (b+π) := by
  have hv := h.active _ (S.max'_mem hs)
  have hl := h.location _ (S.max'_mem hs)
  have hg := opposite_at_gap h.form hv he hl.2 (fun z hz hz' => hz.1.not_ge
    (S.le_max' _ (critical_exhaustion h.form h.feasible hn h.critical h.location h.active hc
      ⟨hl.1.trans hz.1,hz.2⟩ hz')))
  rcases hv.sign with h₁|h₁ <;> rcases he.sign with h₂|h₂ <;> rw [h₁,h₂] at hg ⊢ <;> norm_num at *

end
end StructureCompetition.BinaryForms
