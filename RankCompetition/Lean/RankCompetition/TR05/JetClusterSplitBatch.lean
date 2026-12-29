module

public import RankCompetition.TR05.JetClusterBatch
public import RankCompetition.TR05.JetClusterTwo

/-!
Two distinguished blocks and singleton fillers on a cyclic set of labels.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Cluster
open Circuit Polynomial RankCompetition.TR05.Group
variable {I T A B : Type} {a b c p N d r : ℕ}
namespace Split
open Batches

structure Blocks (I : Type) (q : ℕ) where
  f : Equiv.Perm I
  n : I → ℕ
  l : I → ℕ
  m : I → ℕ
  len : ∀ i, n i=q ∨ n i=q+1
  some : ∀ i, 1 ≤ l i
  fit : ∀ i, l i+m i+2 ≤ q

namespace Blocks
variable {q : ℕ} (D : Blocks I q)

def dst := D.f.trans D.f
def left (i : I) := D.n i - (D.l i+D.m i+2)
def square (i : I) := D.l i^2+D.m i^2
def charge (i : I) := D.n i+D.square i+D.l i+D.m i
def packs (e : I × Fin 3) : Batch I :=
  let i := e.1
  ![⟨i,D.dst i,D.l i+1,1⟩,⟨i,D.dst i,D.m i+1,1⟩,⟨i,D.dst i,1,D.left i⟩] e.2

theorem source (i : I) (j : Fin 3) : (D.packs (i,j)).src=i := by fin_cases j <;> rfl
theorem target (i : I) (j : Fin 3) : (D.packs (i,j)).dst=D.dst i := by fin_cases j <;> rfl

theorem item (i : I) (j : Fin 3) : 0 < (D.packs (i,j)).n ∧ (D.packs (i,j)).n ≤ q := by
  have := D.fit i
  fin_cases j <;> simp [packs] <;> omega

variable [Fintype I]

theorem from_eval (i : I) (g : Batch I → ℕ) :
    fromRow D.packs i g = ∑ j, (D.packs (i,j)).count * g (D.packs (i,j)) := by
  rw [fromRow,Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ i)]
  · simp [D.source]
  intro u _ hu
  simp [D.source,hu]

theorem outgoing (i : I) :
    fromRow D.packs i Batch.n = D.n i ∧
    fromRow D.packs i (fun z => z.n ^ 2) = D.charge i := by
  rw [D.from_eval,D.from_eval]
  have he : D.left i + (D.l i+D.m i+2)=D.n i :=
    Nat.sub_add_cancel (by have := D.fit i;have := D.len i;omega)
  norm_num [Fin.sum_univ_succ,packs,charge,square]
  constructor
  · omega
  nlinarith only [he]

theorem total (hr : ∑ i, D.n i = r) :
    (∑ e, (D.packs e).count * (D.packs e).n) = r := by
  rw [Fintype.sum_prod_type,← hr]
  exact sum_congr rfl fun i _ => (D.from_eval i Batch.n).symm.trans (D.outgoing i).1

theorem fewer [Nonempty I] (hr : ∑ i, D.n i = r) :
    (∑ e, (D.packs e).count) < r := by
  rw [Fintype.sum_prod_type,← hr]
  refine sum_lt_sum_of_nonempty univ_nonempty fun i _ => ?_
  have := D.some i
  have := D.fit i
  have := D.len i
  norm_num [Fin.sum_univ_succ,packs,left]
  omega

theorem inbound (i : I) (g : Batch I → ℕ) :
    toRow D.packs (D.dst i) g =
      ∑ j, if 1 < (D.packs (i,j)).n then (D.packs (i,j)).count*g (D.packs (i,j)) else 0 := by
  rw [toRow,Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ i)]
  · simp [D.target]
  intro u _ hu
  simp [D.target,D.dst.injective.ne hu]

theorem inward (i : I) :
    toRow D.packs i Batch.n ≤ q ∧
      toRow D.packs i (fun z => (z.n-1)^2) = D.square (D.dst.symm i) := by
  obtain ⟨j,rfl⟩ := D.dst.surjective i
  rw [D.inbound,D.inbound,D.dst.symm_apply_apply]
  have := D.some j
  have := D.fit j
  by_cases he : D.m j = 0
  · norm_num [Fin.sum_univ_succ,packs,square,he,show 0<D.l j by omega]
    omega
  norm_num [Fin.sum_univ_succ,packs,square,show 0<D.m j by omega,show 0<D.l j by omega]
  omega

end Blocks
end Split

end Cluster

end RankCompetition.TR05.Jet
