module

public import RankCompetition.TR05.JetClusterMidOddRows

/-!
A packet in each matrix position specifies the nonsingleton blocks.
The unused part of each row consists of singletons.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidOdd

variable {A q s : ℕ}

open Batches

abbrev Cell (A : ℕ) := Fin A × Fin A × Fin 4

def packs (q s : ℕ) (P : Flights A) (e : Cell A) : Batch (Fin A) :=
  let i := e.1
  let j := e.2.1
  let p := P i j
  ![⟨i,j,1,if j=i then size q s i-sent P i else 0⟩,
    ⟨i,j,2,p.two⟩,⟨i,j,3,p.three⟩,⟨i,j,4,p.four⟩] e.2.2

def total (p : Packet) (f : ℕ → ℕ) := p.two*f 2+p.three*f 3+p.four*f 4

variable (q s) (P : Flights A)

theorem src (i j : Fin A) (v : Fin 4) : (packs q s P (i,j,v)).src=i := by
  fin_cases v <;> rfl

theorem dst (i j : Fin A) (v : Fin 4) : (packs q s P (i,j,v)).dst=j := by
  fin_cases v <;> rfl

theorem from_eval (i : Fin A) (f : ℕ → ℕ) :
    fromRow (packs q s P) i (fun z => f z.n) =
    ∑ e : Fin A × Fin 4, (packs q s P (i,e)).count*f (packs q s P (i,e)).n := by
  rw [fromRow,Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ i)]
  · exact sum_congr rfl fun e _ => ite_eq_left (src q s P i e.1 e.2)
  intro u _ hu
  apply sum_eq_zero
  intro e _
  exact ite_eq_right (fun h => hu ((src q s P u e.1 e.2).symm.trans h))

theorem from_value (i : Fin A) (f : ℕ → ℕ) (hf : f 1 = 1) :
    fromRow (packs q s P) i (fun z => f z.n) =
      size q s i-sent P i+∑ j, total (P i j) f := by
  rw [from_eval,Fintype.sum_prod_type]
  have h : size q s i-sent P i =
      ∑ j : Fin A, if j=i then size q s i-sent P i else 0 := by simp
  rw [h,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  norm_num [Fin.sum_univ_succ,packs,hf,total,add_assoc]

theorem to_value (j : Fin A) (f : ℕ → ℕ) :
    toRow (packs q s P) j (fun z => f z.n) = ∑ i, total (P i j) f := by
  rw [toRow,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem j (mem_univ j)]
  · norm_num [Fin.sum_univ_succ,packs,total,add_assoc]
  intro u _ hu
  apply sum_eq_zero
  intro v _
  exact ite_eq_right (fun h => hu ((dst q s P i u v).symm.trans h.1))

theorem incoming (j : Fin A) :
    toRow (packs q s P) j Batch.n = received P j ∧
    toRow (packs q s P) j (fun z => (z.n-1)^2) = bill P j := by
  constructor
  · have h := to_value q s P j id
    rw [show (fun z : Batch (Fin A) => id z.n) = Batch.n from rfl] at h
    rw [h,received]
    refine sum_congr rfl fun i _ => ?_
    simp only [total,id_eq,Packet.mass]
    ring
  · rw [to_value q s P j (fun u => (u-1)^2),bill]
    refine sum_congr rfl fun i _ => ?_
    norm_num [total,Packet.cost]
    ring

end RankCompetition.TR05.Jet.Cluster.MidOdd
