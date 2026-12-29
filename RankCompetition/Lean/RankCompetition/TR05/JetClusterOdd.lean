module

public import RankCompetition.TR05.JetClusterEvenData

/-!
Five rows with an odd smaller edge. The only nonsingleton source sends
a triple to row zero and the remaining pairs or triple to row two.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster

namespace Odd

open RankCompetition.TR05.Jet.Cluster.Even (Batch nextRow prevRow fromRow toRow)

def batches (q u v : ℕ) : Fin 7 → Batch :=
  ![⟨0,0,1,q⟩,⟨1,0,1,q+1⟩,⟨2,0,1,q⟩,⟨4,0,1,q+1⟩,
    ⟨3,0,3,1⟩,⟨3,2,2,u⟩,⟨3,2,3,v⟩]

def lengths (q : ℕ) : Fin 5 → ℕ := ![q,q+1,q,q+1,q+1]
def squares (q u v : ℕ) : Fin 5 → ℕ := ![q,q+1,q,9+4*u+9*v,q+1]
def width (u v : ℕ) : Fin 5 → ℕ := ![3,0,2*u+3*v,0,0]
def cost (u v : ℕ) : Fin 5 → ℕ := ![4,0,u+4*v,0,0]

variable {q u v : ℕ}

theorem balance (h : q = 2*u+3*v+2) (i : Fin 5) :
    fromRow (batches q u v) i Batch.n = lengths q i ∧
    fromRow (batches q u v) i (fun z => z.n ^ 2) = squares q u v i ∧
    toRow (batches q u v) i Batch.n = width u v i ∧
    toRow (batches q u v) i (fun z => (z.n-1)^2) = cost u v i := by
  fin_cases i <;>
    norm_num [fromRow,toRow,Fin.sum_univ_succ,batches,lengths,squares,width,cost] <;> omega

theorem bounds (h : q = 2*u+3*v+2) (hv : v ≤ 1) (i : Fin 5) :
    lengths q i ≤ 2*q+1 ∧ lengths q i + lengths q (prevRow i) ≤ 2*q+5 ∧
    width u v i ≤ 2*q+1-lengths q i ∧
    5*q+3-lengths q i + lengths q (prevRow i)^2 + cost u v i ≤
    (2*q+1-lengths q i)*(2*q+5-lengths q i) + squares q u v (prevRow i) := by
  have h₁ : 2*q+1-q=q+1 := by omega
  have h₂ : 2*q+5-q=q+5 := by omega
  have h₃ : 5*q+3-q=4*q+3 := by omega
  have h₄ : 2*q+1-(q+1)=q := by omega
  have h₅ : 2*q+5-(q+1)=q+4 := by omega
  have h₆ : 5*q+3-(q+1)=4*q+2 := by omega
  fin_cases i <;> norm_num [prevRow,lengths,squares,width,cost,h₁,h₂,h₃,h₄,h₅,h₆] <;>
    (repeat' apply And.intro) <;> first | omega | nlinarith

theorem routes (q u v : ℕ) (e : Fin 7) :
    0 < (batches q u v e).n ∧
    lengths q (batches q u v e).src + 1 ≤
      2*q+1-lengths q (nextRow (batches q u v e).src)+(batches q u v e).n ∧
    (1 < (batches q u v e).n →
      (batches q u v e).dst ≠ (batches q u v e).src ∧
      (batches q u v e).dst ≠ nextRow (batches q u v e).src ∧
      (batches q u v e).n + lengths q (prevRow (batches q u v e).dst) +
        lengths q (batches q u v e).dst ≤ 2*q+5) := by
  fin_cases e <;> norm_num [batches,lengths,nextRow,prevRow] <;> omega

end Odd

theorem odd_edge {q : ℕ} (hq : 2 ≤ q) (hne : q ≠ 3) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin 5) T), D.Ready (2*q+1) (2*q+5) (5*q+3) := by
  obtain ⟨u,v,h,hv⟩ : ∃ u v : ℕ, q = 2*u+3*v+2 ∧ v ≤ 1 := by
    by_cases h : q%2 = 0
    · exact ⟨q/2-1,0,by omega,by omega⟩
    · exact ⟨(q-5)/2,1,by omega,by omega⟩
  refine Even.build (Odd.batches q u v) (Odd.lengths q) (Odd.squares q u v)
    (Odd.width u v) (Odd.cost u v) ?_ ?_ (Odd.balance h) (Odd.bounds h hv) (Odd.routes q u v)
  · norm_num [Fin.sum_univ_succ,Odd.batches]
    omega
  · norm_num [Fin.sum_univ_succ,Odd.batches]
    omega

end RankCompetition.TR05.Jet.Cluster
