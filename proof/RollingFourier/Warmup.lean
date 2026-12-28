module
public import RollingFourier.ChargeSums

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

/-- At each ordinary gate the old pivots persist and one fresh pivot
appears. Given the LOCAL-FLAG large-pivot threshold, D steps at least
double the D-th largest pivot; this is the exact combinatorial warm-up
used by ROLLING-POOLS §2. The input implication is supplied by
Selection.large on actual ordinary gates. -/
theorem warmup_doubles (P : ℕ → Finset ℕ) (z : ℕ → ℕ) (D M : ℕ)
    (hP : ∀ i, P (i+1) = insert (z i) (P i))
    (hfresh : ∀ i, z i ∉ P i)
    (hlarge : ∀ i N, D ≤ ((P i).filter fun j => N ≤ j).card → 2*N ≤ z i)
    (hstart : D ≤ ((P 0).filter fun j => M ≤ j).card) :
    D ≤ ((P D).filter fun j => 2*M ≤ j).card := by
  classical
  have hmon : ∀ i, P 0 ⊆ P i := by
    intro i
    induction i with
    | zero => exact Subset.rfl
    | succ i ih =>
      rw [hP]
      exact ih.trans (subset_insert _ _)
  have hm (i : ℕ) : D ≤ ((P i).filter fun j => M ≤ j).card :=
    hstart.trans (card_le_card (filter_subset_filter _ (hmon i)))
  have hnew (i : ℕ) : 2*M ≤ z i := hlarge i M (hm i)
  have hcount (i : ℕ) : i ≤ ((P i).filter fun j => 2*M ≤ j).card := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [hP,Finset.filter_insert,ite_eq_left (hnew i),card_insert_of_notMem]
      · omega
      · exact fun h => hfresh i (mem_filter.1 h).1
  exact hcount D

/-- Iterate the warm-up over blocks of D ordinary gates. After k blocks
the original D-th largest positive pivot has grown by at least 2^k. -/
theorem repeated_warmup (P : ℕ → Finset ℕ) (z : ℕ → ℕ) (D M : ℕ)
    (hP : ∀ i, P (i+1) = insert (z i) (P i))
    (hfresh : ∀ i, z i ∉ P i)
    (hlarge : ∀ i N, D ≤ ((P i).filter fun j => N ≤ j).card → 2*N ≤ z i)
    (hstart : D ≤ ((P 0).filter fun j => M ≤ j).card) (k : ℕ) :
    D ≤ ((P (k*D)).filter fun j => (2^k)*M ≤ j).card := by
  induction k with
  | zero => simpa using hstart
  | succ k ih =>
    have hs := warmup_doubles (fun i => P (k*D+i)) (fun i => z (k*D+i)) D ((2^k)*M)
      (fun i => by simpa [Nat.add_assoc] using hP (k*D+i))
      (fun i => hfresh _) (fun i N => hlarge _ N) (by simpa using ih)
    rw [show 2*(2^k*M) = 2^(k+1)*M by rw [pow_succ]; ring] at hs
    simpa [Nat.succ_mul] using hs

/-- Finite block variant: only D available ordinary choices are needed,
with no assertion about nonexistent gates after the block. -/
theorem warmup_finite_doubles (P : ℕ → Finset ℕ) (z : ℕ → ℕ) (D M : ℕ)
    (hP : ∀ i < D, P (i+1) = insert (z i) (P i))
    (hfresh : ∀ i < D, z i ∉ P i)
    (hlarge : ∀ i < D, ∀ N, D ≤ ((P i).filter fun j => N ≤ j).card → 2*N ≤ z i)
    (hstart : D ≤ ((P 0).filter fun j => M ≤ j).card) :
    D ≤ ((P D).filter fun j => 2*M ≤ j).card := by
  classical
  have hmon : ∀ i ≤ D, P 0 ⊆ P i := by
    intro i
    induction i with
    | zero => intro _; exact Subset.rfl
    | succ i ih =>
      intro hi
      rw [hP i (by omega)]
      exact (ih (by omega)).trans (subset_insert _ _)
  have hm (i : ℕ) (hi : i < D) : D ≤ ((P i).filter fun j => M ≤ j).card :=
    hstart.trans (card_le_card (filter_subset_filter _ (hmon i hi.le)))
  have hnew (i : ℕ) (hi : i < D) : 2*M ≤ z i := hlarge i hi M (hm i hi)
  have hcount (i : ℕ) : i ≤ D → i ≤ ((P i).filter fun j => 2*M ≤ j).card := by
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have hit : i < D := by omega
      rw [hP i hit,Finset.filter_insert,ite_eq_left (hnew i hit),card_insert_of_notMem]
      · have H := ih hit.le
        omega
      · exact fun h => hfresh i hit (mem_filter.1 h).1
  exact hcount D le_rfl

end
end MultiplicationBudget.RollingFourier
