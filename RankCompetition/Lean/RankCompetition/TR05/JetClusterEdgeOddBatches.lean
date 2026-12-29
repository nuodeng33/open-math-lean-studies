module

public import RankCompetition.TR05.JetClusterEdgeOddCounts

/-!
A sending row has u ordinary pairs, v triples and one pair for the
shared receiver. The remaining rows have only singleton blocks.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.EdgeOdd.Rows

open Batches
variable {A q s : ℕ} (c : Rows A q s)

def packs (e : Fin A × Fin 4) : Batch (Fin A) :=
  let i := e.1
  ![⟨i,i,1,if c.sends i then 0 else c.size i⟩,
    ⟨i,c.target i,2,if c.sends i then c.u else 0⟩,
    ⟨i,c.target i,3,if c.sends i then c.v else 0⟩,
    ⟨i,c.shared,2,if c.sends i then 1 else 0⟩] e.2

theorem src (i : Fin A) (j : Fin 4) : (c.packs (i,j)).src = i := by
  fin_cases j <;> rfl

theorem from_eval (i : Fin A) (f : Batch (Fin A) → ℕ) :
    fromRow c.packs i f = ∑ j, (c.packs (i,j)).count * f (c.packs (i,j)) := by
  rw [fromRow,Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ i)]
  · simp [src]
  · intro u _ hu
    simp [src,hu]

theorem outgoing (i : Fin A) :
    fromRow c.packs i Batch.n = c.size i ∧
    fromRow c.packs i (fun z => z.n ^ 2) = c.charge i := by
  rw [c.from_eval,c.from_eval]
  by_cases hi : c.sends i
  · have h : c.size i = q+1 := ite_eq_right (not_lt.mpr hi.1)
    have := c.mass
    norm_num [Fin.sum_univ_succ,packs,charge,hi,h]
    omega
  · norm_num [Fin.sum_univ_succ,packs,charge,hi]

theorem total : (∑ e, (c.packs e).count * (c.packs e).n) = A*q+s := by
  rw [Fintype.sum_prod_type,← c.total_size]
  exact sum_congr rfl fun i _ => (c.from_eval i Batch.n).symm.trans (c.outgoing i).1

theorem fewer : (∑ e, (c.packs e).count) < A*q+s := by
  rw [Fintype.sum_prod_type,← c.total_size]
  have hf (i : Fin A) (hi : c.sends i) :
      (∑ j, (c.packs (i,j)).count) < c.size i := by
    have h : c.size i = q+1 := ite_eq_right (not_lt.mpr hi.1)
    have := c.mass
    norm_num [Fin.sum_univ_succ,packs,hi,h]
    omega
  apply sum_lt_sum
  · intro i _
    by_cases hi : c.sends i
    · exact (hf i hi).le
    · norm_num [Fin.sum_univ_succ,packs,hi]
  have := c.short
  have := c.sum
  exact ⟨⟨c.l,by omega⟩,mem_univ _,hf _ ⟨le_rfl,c.short⟩⟩

theorem to_eval (j : Fin A) (f : ℕ → ℕ) :
    toRow c.packs j (fun z => f z.n) =
      (if c.receives j then c.u*f 2+c.v*f 3 else 0) +
        (if j=c.shared then f 2*(s-c.l) else 0) := by
  rw [toRow,Fintype.sum_prod_type,← c.target_count,← c.common_count,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : c.sends i
  · by_cases ht : c.target i = j <;> by_cases h : c.shared = j <;>
      norm_num [Fin.sum_univ_succ,packs,hi,ht,h,add_assoc]
  · norm_num [Fin.sum_univ_succ,packs,hi]

theorem incoming (j : Fin A) :
    toRow c.packs j Batch.n = c.width j ∧
    toRow c.packs j (fun z => (z.n-1)^2) = c.cost j := by
  have := c.mass
  constructor
  · have e : c.u*2+c.v*3=q-1 := by omega
    simpa only [width,id_eq,e] using c.to_eval j id
  · have h := c.to_eval j (fun u => (u-1)^2)
    norm_num [mul_comm c.v 4] at h
    exact h

end RankCompetition.TR05.Jet.Cluster.EdgeOdd.Rows
