module

public import StructureCompetition.BinaryForms.Gaps

/-! Projective Rolle inequality with full multiplicity at the excluded direction and arbitrary orders elsewhere. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open scoped ContDiff
variable {d n : ℕ} {P : ℝ[X]} {f : ℝ → ℝ} {S T : Finset ℝ} {w : ℝ → ℕ}
  {a q : ℝ}

theorem root_union (hs : ∀ t∈S, t∈Ioc a (a+π)) (hw : ∀ t∈S, Vanishes f t (w t))
    (ht : ∀ t∈T, t∈Ioc a (a+π) ∧ f t=0) (hd : Disjoint T S)
    (hn : n≤(∑ t∈S, w t)+T.card) : RootMass f n := by
  let v := fun t => if t∈S then w t else 1
  refine RootMass.of_orders (S := S∪T) (a := a) (w := v) ?_ ?_ ?_
  · intro t h
    exact (Finset.mem_union.mp h).elim (hs t) (fun hh => (ht t hh).1)
  · intro t h
    rcases Finset.mem_union.mp h with h₁|h₂
    · rw [show v t=w t by simp [v,h₁]]
      exact hw t h₁
    rw [show v t=1 by simp [v,Finset.disjoint_left.mp hd h₂]]
    exact ⟨(ht t h₂).2,trivial⟩
  rw [Finset.sum_union hd.symm]
  have he : ∑ t∈S, v t=∑ t∈S, w t := Finset.sum_congr rfl fun t ht => by simp [v,ht]
  have hh : ∑ t∈T, v t=T.card := by
    rw [Finset.sum_congr rfl (g := fun _ => 1) (fun t hm => by
      simp [v,Finset.disjoint_left.mp hd hm])]
    simp
  rwa [he,hh]

def residual (w : ℝ → ℕ) (x t : ℝ) := if t=x then w t else w t-1

theorem residual_sum (h : ∀ t∈S, 0<w t) (x : ℝ) :
    (∑ t∈S, residual w x t)+(S.erase x).card=∑ t∈S, w t := by
  have he : (S.erase x).card=∑ t∈S, if t=x then (0:ℕ) else 1 := by
    have he : S.erase x=S.filter (fun t => t≠x) := by ext t; simp [and_comm]
    rw [he]
    have hh := Finset.sum_filter (s := S) (fun t => t≠x) (fun _ => (1:ℕ))
    simpa using hh
  rw [he,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  unfold residual
  split
  · exact Nat.add_zero _
  exact Nat.sub_add_cancel (h t ht)

theorem Marks.gap_roots (h : Marks f (q-π/2) S w) (hf : Differentiable ℝ f) (d : ℕ) :
    ∃ T : Finset ℝ, Disjoint T S ∧ T.card=(S.erase (q-π/2+π)).card-1 ∧
      ∀ t∈T, t∈Ioc (q-π/2) (q-π/2+π) ∧ sweep (d+1) q f t=0 := by
  let U := S.erase (q-π/2+π)
  have loc (t) (ht : t∈U) : t∈Ioo (q-π/2) (q-π/2+π) := by
    have hv := h.loc _ (Finset.mem_of_mem_erase ht)
    exact ⟨hv.1,lt_of_le_of_ne hv.2 (Finset.mem_erase.mp ht).1⟩
  have zero (t) (ht : t∈U) : f t=0 := by
    have hs := Finset.mem_of_mem_erase ht
    exact (h.root _ hs).zero (h.pos _ hs)
  obtain ⟨T,hd,hc,hh⟩ := gap_picks (S := U) (G := gaps U)
    (p := fun t => sweep (d+1) q f t=0) (Finset.Subset.refl _) (by
      intro u hu
      have g := gap_mem.mp hu
      exact sweep_between hf d g.lt (loc _ g.left).1 (loc _ g.right).2
        (zero _ g.left) (zero _ g.right))
  have hint (t) (ht : t∈T) : t∈Ioo (q-π/2) (q-π/2+π) := by
    obtain ⟨u,hu,he⟩ := (hh t ht).2
    have g := gap_mem.mp hu
    exact ⟨(loc _ g.left).1.trans he.1,he.2.trans (loc _ g.right).2⟩
  exact ⟨T,Finset.disjoint_left.mpr fun t ht hs =>
    Finset.disjoint_left.mp hd ht (Finset.mem_erase.mpr ⟨(hint t ht).2.ne,hs⟩),
    hc.trans (gap_card _),fun t ht => ⟨Ioo_subset_Ioc_self (hint t ht),(hh t ht).1⟩⟩

theorem RootMass.sweep (h : RootMass (traceForm (d+1) P) n) (hp : Form (d+1) P) (q : ℝ) :
    RootMass (BinaryForms.sweep (d+1) q (traceForm (d+1) P)) (n-1) := by
  obtain ⟨S,w,hm,hn⟩ := h.at_chart hp (q-π/2)
  have hf := trace_smooth (d+1) P ∞
  obtain ⟨T,hd,hc,ht⟩ := hm.gap_roots (contDiff_infty_iff_deriv.mp hf).1 d
  apply root_union (w := residual w (q-π/2+π)) hm.loc _ ht hd
  · have he := residual_sum hm.pos (q-π/2+π)
    omega
  intro t hs
  unfold residual
  split
  · rename_i he
    exact (hm.root t hs).pole hf (by rw [he,show q-π/2+π-q=π/2 by ring,cos_pi_div_two]) _
  exact (hm.root t hs).sweep hf _ _

end
end StructureCompetition.BinaryForms
