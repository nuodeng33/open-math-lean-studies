module

public import Variations.Route

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open ReverseBounds BudgetAsymptotics.Circuit Module Submodule

variable {K : Type} [Field K] [CharZero K] {b n i j : ℕ} {V : Space K} {p q : K[X]}
  {P : Route K} {d : Diff K}

abbrev Directions (K : Type) [Field K] [CharZero K] := Submodule K (Diff K)

lemma vary_unit (d : Diff K) : vary d 1 = 0 := by
  ext i
  rw [coeff_vary,coeff_one,coeff_zero]
  split <;> simp

lemma vary_X (d : Diff K) : vary d X = 0 := by
  ext i
  rw [coeff_vary,coeff_X,coeff_zero]
  split <;> simp

lemma vary_start (d : Diff K) (hp : p ∈ inputs K) : vary d p ∈ inputs K := by
  obtain ⟨a,c,rfl⟩ := Submodule.mem_span_pair.mp hp
  rw [vary_add,vary_smul,vary_smul,vary_unit,vary_X,smul_zero,zero_add,smul_zero,zero_add]
  exact Submodule.mem_span_pair.mpr ⟨_,_,rfl⟩

namespace Route

def freeze (P : Route K) (S : Directions K) : ℕ → Directions K
  | 0 => S
  | i+1 => (P.freeze S i ⊓ (atPoly (P.f i)).ker) ⊓ (atPoly (P.g i)).ker

def half (P : Route K) (S : Directions K) (i : ℕ) :=
  P.freeze S i ⊓ (atPoly (P.f i)).ker

lemma freezes (P : Route K) (S : Directions K) (i : ℕ) :
    d ∈ P.freeze S (i+1) ↔ (d ∈ P.freeze S i ∧ vary d (P.f i) = 0) ∧ vary d (P.g i) = 0 :=
  Iff.rfl

lemma freeze_le (P : Route K) (S : Directions K) (hi : i ≤ j) :
    P.freeze S j ≤ P.freeze S i := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [freeze]
    exact inf_le_left.trans (inf_le_left.trans ih)

lemma freeze_subset (P : Route K) (S : Directions K) (i : ℕ) : P.freeze S i ≤ S :=
  P.freeze_le S (Nat.zero_le i)

lemma freeze_mono (P : Route K) {S T : Directions K} (h : S ≤ T) (i : ℕ) :
    P.freeze S i ≤ P.freeze T i := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [freeze,freeze]
    exact inf_le_inf (inf_le_inf ih le_rfl) le_rfl

lemma product_fixed (P : Route K) {S : Directions K} (h : d ∈ P.freeze S j) (lt : i < j) :
    vary d (P.product i) = 0 := by
  obtain ⟨⟨_,left⟩,right⟩ := (P.freezes S i).mp (P.freeze_le S lt h)
  rw [product,vary_mul,left,right,mul_zero,mul_zero,zero_add]

lemma Valid.preserve (h : P.Valid b n) (hi : i ≤ n) {S : Directions K}
    (hd : d ∈ P.freeze S i) (hp : p ∈ P.V i) : vary d p ∈ P.V i := by
  induction i generalizing p with
  | zero =>
    rw [h.init] at hp ⊢
    exact vary_start d hp
  | succ i ih =>
    have he := (h.gate i hi).next
    rw [he] at hp ⊢
    obtain ⟨v,hv,c,rfl⟩ := split_mem hp
    have hx := ih (by omega) (P.freeze_le S (Nat.le_succ i) hd) hv
    rw [vary_add,vary_smul,P.product_fixed hd (Nat.lt_succ_self _),smul_zero,zero_add]
    exact (adjoin _ _).add_mem (old_mem hx)
      ((adjoin _ _).smul_mem _ (new_mem _ _))

end Route

end
end MultiplicationBudget.Variations
