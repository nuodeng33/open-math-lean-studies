module

public import RankCompetition.TR05.JetClusterMidOddBatches

/-!
A single inequality per source for the number of blocks, and an exact
expression for the sum of the block squares.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidOdd

variable {A q s : ℕ}

open Batches

def squares (q s : ℕ) (P : Flights A) (i : Fin A) :=
  size q s i + sent P i + saved P i

namespace Fits
variable {P : Flights A} {H : Bounds A q s} (D : Fits H P)

include D in
theorem outgoing (i : Fin A) :
    fromRow (packs q s P) i Batch.n = size q s i ∧
    fromRow (packs q s P) i (fun z => z.n^2) = squares q s P i := by
  have h := D.limit i
  constructor
  · have ht := from_value q s P i id rfl
    have he (p : Packet) : total p id=p.mass := by
      simp only [total,id_eq,Packet.mass]
      ring
    simp only [he,id_eq] at ht
    rw [ht,← sent]
    omega
  · have ht := from_value q s P i (fun x => x^2) (by decide)
    have he (p : Packet) : total p (fun x => x^2) = p.mass+p.mass+p.gain := by
      unfold total Packet.mass Packet.gain
      ring
    simp only [he,sum_add_distrib] at ht
    rw [ht,squares]
    unfold sent saved at *
    omega

include D in
theorem length : (∑ e, (packs q s P e).count * (packs q s P e).n) = A*q+s := by
  rw [Fintype.sum_prod_type,← H.total]
  refine sum_congr rfl fun i _ => ?_
  exact (from_eval q s P i id).symm.trans (D.outgoing i).1

include D in
theorem fewer : (∑ e, (packs q s P e).count) < A*q+s := by
  have bound (i : Fin A) :
      2*(∑ e : Fin A × Fin 4, (packs q s P (i,e)).count)+sent P i ≤ 2*size q s i := by
    have h := from_value q s P i (fun _ => 1) rfl
    rw [from_eval q s P i (fun _ => 1)] at h
    simp only [mul_one] at h
    have hd : 2*(∑ j, total (P i j) (fun _ => 1)) ≤ sent P i := by
      rw [mul_sum,sent]
      refine sum_le_sum fun j _ => ?_
      simp only [total,mul_one,Packet.mass]
      omega
    have := D.limit i
    omega
  rw [Fintype.sum_prod_type,← H.total]
  apply sum_lt_sum
  · intro i _
    have := bound i
    omega
  have := H.pos
  have := H.short
  let i : Fin A := ⟨A-s,by omega⟩
  have h := (D.high i le_rfl (by dsimp [i]; omega)).1
  refine ⟨i,mem_univ _,?_⟩
  have := bound i
  omega

end Fits

end RankCompetition.TR05.Jet.Cluster.MidOdd
