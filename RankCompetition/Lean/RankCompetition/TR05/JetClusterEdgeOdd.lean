module

public import RankCompetition.TR05.JetClusterEdgeOddRows
public import RankCompetition.TR05.JetClusterEdgeOddBatches

/-!
The odd first edge for at least six rows. The number of triples can be
chosen within one of a third of the high row count, correcting parity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster

namespace EdgeOdd.Rows

variable {A q s : ℕ} (c : Rows A q s)

theorem single_bound (i : Fin A) (h : ¬ c.sends i) :
    c.size i + c.size (c.rotate i) ≤ 2*q+1 := by
  have := c.sum
  have := c.short
  unfold sends at h
  simp only [size,after]
  split_ifs <;> omega

theorem drop (i j : Fin A) (h : c.sends i) (ht : j=c.target i ∨ j=c.shared) :
    j ≠ i ∧ j ≠ c.rotate i := by
  have := c.low
  unfold sends at h
  have hx : j.val < i.val := by
    rcases ht with rfl | rfl <;> simp only [target,shared] <;> omega
  have hy : i.val < (c.rotate i).val := by rw [after,ite_eq_left h.2]; omega
  exact ⟨fun e => hx.ne (congrArg Fin.val e), fun e => (hx.trans hy).ne (congrArg Fin.val e)⟩

theorem data (e : Fin A × Fin 4) (hc : 0 < (c.packs e).count) :
    0 < (c.packs e).n ∧ (c.packs e).n ≤ 3 ∧
    ((c.packs e).n = 1 → ¬ c.sends e.1) ∧
    (1 < (c.packs e).n → c.sends e.1 ∧
      ((c.packs e).dst=c.target e.1 ∨ (c.packs e).dst=c.shared)) := by
  obtain ⟨i,j⟩ := e
  by_cases h : c.sends i <;> fin_cases j <;> norm_num [packs,h] at hc <;> norm_num [packs,h]

theorem routes (e : Fin A × Fin 4) (hc : 0 < (c.packs e).count) :
    0 < (c.packs e).n ∧
    c.size (c.packs e).src + 1 ≤ 2*q+1-c.size (c.rotate (c.packs e).src)+(c.packs e).n ∧
    (1 < (c.packs e).n → (c.packs e).dst ≠ (c.packs e).src ∧
      (c.packs e).dst ≠ c.rotate (c.packs e).src ∧
      (c.packs e).n + c.size (c.rotate.symm (c.packs e).dst) + c.size (c.packs e).dst ≤ 2*q+A) := by
  have he : (c.packs e).src = e.1 := c.src e.1 e.2
  rw [he]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := c.data e hc
  refine ⟨h₀,?_,?_⟩
  · by_cases h : (c.packs e).n = 1
    · have := c.single_bound e.1 (h₂ h)
      omega
    · have := c.small e.1
      have := c.small (c.rotate e.1)
      omega
  intro h
  obtain ⟨hd,ht⟩ := h₃ h
  obtain ⟨hn,hf⟩ := c.drop _ _ hd ht
  have := c.small (c.packs e).dst
  have := c.small (c.rotate.symm (c.packs e).dst)
  have := c.ha
  exact ⟨hn,hf,by omega⟩

end EdgeOdd.Rows

theorem edge_odd_three {A q s : ℕ} (ha : 6 ≤ A) (hq : 3*A ≤ q)
    (hs : A < 2*s) (hsl : 4*s < 3*A) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin A) T),
      D.Ready (2*q+1) (2*q+A) (A*q+s) := by
  obtain ⟨c⟩ := EdgeOdd.split ha hq hs hsl
  refine Batches.build c.packs c.rotate c.turn c.size c.charge c.width c.cost
    c.total c.fewer ?_ c.bounds c.routes
  exact fun i => ⟨(c.outgoing i).1,(c.outgoing i).2,c.incoming i⟩

theorem edge_odd_general {A q s : ℕ} (ha : 6 ≤ A) (hq : 6*A ≤ q)
    (hs : A < 2*s) (hsl : 4*s < 3*A) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin A) T),
      D.Ready (2*q+1) (2*q+A) (A*q+s) :=
  edge_odd_three ha (by omega) hs hsl

end RankCompetition.TR05.Jet.Cluster
