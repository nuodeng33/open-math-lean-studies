module

public import RankCompetition.TR05.JetClusterEdgeEvenSplit

/-! Row sums of the four types of blocks at the even boundary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.EdgeEven
open Batches

variable {A q s : ℕ}

def squares (q s : ℕ) (i : Fin A) :=
  singles q s i + 4*high s i + 4*pairs q s i + 9*triples q s i

namespace Limits
variable (H : Limits A q s)

def data (e : Fin A × Fin 4) : Batch (Fin A) :=
  let i := e.1
  ![⟨i,i,1,singles q s i⟩,⟨i,H.root,2,high s i⟩,
    ⟨i,H.target i,2,pairs q s i⟩,⟨i,H.target i,3,triples q s i⟩] e.2

theorem row (i : Fin A) (v : ℕ → ℕ) :
    fromRow H.data i (fun z => v z.n) =
      singles q s i*v 1 + high s i*v 2 + pairs q s i*v 2 + triples q s i*v 3 := by
  rw [fromRow,Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ _)]
  · simp [data,Fin.sum_univ_succ,add_assoc]
  intro j _ hj
  simp [data,Fin.sum_univ_succ,hj]

theorem source (i : Fin A) :
    fromRow H.data i Batch.n = size q s i ∧
    fromRow H.data i (fun z => z.n ^ 2) = squares q s i := by
  obtain ⟨hp,hn,_⟩ := H.split i
  constructor
  · rw [show Batch.n = (fun z : Batch (Fin A) => id z.n) from rfl,H.row]
    simp only [id_eq,mul_one]
    omega
  rw [H.row i (fun k => k^2),squares]
  ring

theorem counts :
    (∑ e, (H.data e).count * (H.data e).n) = A*q+s ∧
    (∑ e, (H.data e).count) < A*q+s := by
  have hs := H.total
  have hv := H.gap
  have hu := H.rem
  constructor
  · rw [← hs,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨hp,hn,_⟩ := H.split i
    simp [data,Fin.sum_univ_succ]
    omega
  have hh : (∑ e, (H.data e).count) + s ≤ A*q+s := by
    calc
      _ = (∑ e, (H.data e).count) + ∑ i : Fin A, high s i := by
        rw [high_sum (by omega : 2*s ≤ A)]
      _ ≤ _ := by
        rw [← hs,Fintype.sum_prod_type,← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        obtain ⟨hp,hn,_⟩ := H.split i
        simp [data,Fin.sum_univ_succ]
        omega
  omega

theorem received (i : Fin A) (v : ℕ → ℕ) :
    toRow H.data i (fun z => v z.n) =
      (if H.root = i then s * v 2 else 0) +
      ∑ j, if H.target j = i then pairs q s j * v 2 + triples q s j * v 3 else 0 := by
  have hg := H.gap
  have hh : (if H.root = i then s * v 2 else 0) =
      ∑ j : Fin A, if H.root = i then high s j * v 2 else 0 := by
    by_cases he : H.root = i
    · simp only [ite_eq_left he,← sum_mul,high_sum (by omega : 2*s ≤ A)]
    simp [he]
  rw [toRow,Fintype.sum_prod_type,hh,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : H.target j = i <;> simp [data,Fin.sum_univ_succ,hj]

end Limits

end RankCompetition.TR05.Jet.Cluster.EdgeEven
