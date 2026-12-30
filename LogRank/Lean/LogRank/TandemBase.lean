module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Common rows for a tuple of columns sampled with replacement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tandem

open Finset
open scoped Classical
variable {X Y : Type} {k p : ℕ}

def common (P : X → Finset Y) (A : Finset X) (U : Finset Y) (v : Fin k → Y) :=
  A.filter fun x => ∀ j, v j ∈ U ∩ P x

def weight [Fintype Y] (P : X → Finset Y) (A : Finset X) (U : Finset Y) (k p : ℕ) :=
  ∑ v : Fin k → Y, (common P A U v).card ^ p

theorem tuple_count [Fintype Y] (U : Finset Y) (k : ℕ) :
    (∑ v : Fin k → Y, if ∀ j, v j ∈ U then (1 : ℕ) else 0) = U.card ^ k := by
  have hu : U.card = ∑ y : Y, if y ∈ U then (1 : ℕ) else 0 := by simp
  rw [hu,Fintype.sum_pow]
  apply sum_congr rfl
  intro v _
  split
  next hv => simp [hv]
  next hv =>
    obtain ⟨i,hi⟩ := not_forall.mp hv
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

theorem total [Fintype Y] (P : X → Finset Y) (A : Finset X) (U : Finset Y) (k : ℕ) :
    (∑ v : Fin k → Y, (common P A U v).card) = ∑ x ∈ A, (U ∩ P x).card ^ k := by
  simp_rw [← tuple_count _ k]
  rw [sum_comm (s := A)]
  simp only [common, sum_boole, Nat.cast_id]

theorem weight_le [Fintype Y] (P : X → Finset Y) (A : Finset X) (U : Finset Y)
    (k : ℕ) (hp : 1 ≤ p) :
    weight P A U k p ≤ U.card ^ k * A.card ^ p := by
  rw [← tuple_count U k, sum_mul]
  apply sum_le_sum
  intro v _
  split
  next => rw [one_mul]; exact Nat.pow_le_pow_left (card_filter_le ..) _
  next hv =>
    have he : common P A U v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hv (fun j => (mem_inter.mp ((mem_filter.mp hx).2 j)).1)
    simp [he, zero_pow (by omega : p ≠ 0)]

end LogRank.Tandem
