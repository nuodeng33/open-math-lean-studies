module

public import Variations.TangentCut

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module ReverseBounds BudgetAsymptotics.Circuit

variable {K : Type} [Field K] {b n i j : ℕ} {D : Finset ℕ}
  {P : Route K} {V : Space K} {p v : K[X]}

open Classical in
def degrees (V : Space K) : Finset ℕ :=
  if h : FiniteDimensional K V then (finite_pivots h).choose else ∅

lemma canonical_pivots (h : FiniteDimensional K V) : Pivots V (degrees V) := by
  rw [degrees,dite_eq_left h]
  exact (finite_pivots h).choose_spec.1

structure Reduced (V : Space K) (p v : K[X]) : Prop where
  old : v ∈ V
  fresh : (p-v).natDegree ∉ degrees V
  bound : (p-v).natDegree ≤ p.natDegree
  pivots : Pivots (adjoin V p) (insert (p-v).natDegree (degrees V))

open Classical in
def correction (V : Space K) (p : K[X]) : K[X] :=
  if h : ∃ v, Reduced V p v then h.choose else 0

lemma reduced (h : FiniteDimensional K V) (hp : p ∉ V) : Reduced V p (correction V p) := by
  obtain ⟨v,hv,fresh,bound,hpiv⟩ := (canonical_pivots h).reduce hp
  have hit : ∃ v, Reduced V p v := ⟨v,hv,fresh,bound,hpiv⟩
  rw [correction,dite_eq_left hit]
  exact hit.choose_spec

namespace Route

def old (P : Route K) (i : ℕ) := degrees (P.V i)
def adjust (P : Route K) (i : ℕ) := correction (P.V i) (P.product i)
def z (P : Route K) (i : ℕ) := (P.product i-P.adjust i).natDegree
def a (P : Route K) (i : ℕ) := (P.f i).natDegree

lemma Valid.reduced (h : P.Valid b n) (hi : i < n) : Reduced (P.V i) (P.product i) (P.adjust i) :=
  Variations.reduced (history_bound (h.history hi.le)).finite (h.gate i hi).fresh

lemma Valid.pivots (h : P.Valid b n) (hi : i ≤ n) : Pivots (P.V i) (P.old i) :=
  canonical_pivots (history_bound (h.history hi)).finite

lemma Valid.card (h : P.Valid b n) (hi : i ≤ n) : (P.old i).card = i+2 :=
  (pivot_card (h.pivots hi) (history_bound (h.history hi)).finite).trans (history_dim (h.history hi))

lemma Valid.init_rows (h : P.Valid b n) : P.old 0 = {0,1} := by
  have hp := h.pivots (Nat.zero_le n)
  rw [h.init] at hp
  exact pivot_unique hp (pivot_inputs _)

lemma Valid.insert (h : P.Valid b n) (hi : i < n) :
    P.old (i+1) = insert (P.z i) (P.old i) := by
  have hp := h.pivots hi
  rw [(h.gate _ hi).next] at hp
  exact pivot_unique hp (h.reduced hi).pivots

lemma Valid.subset (h : P.Valid b n) (le : i ≤ j) (hj : j ≤ n) : P.old i ⊆ P.old j := by
  intro k hk
  obtain ⟨p,hp,nz,rfl⟩ := (h.pivots (le.trans hj) k).mp hk
  exact (h.pivots hj).mem (h.mono le hj hp) nz

lemma Valid.fresh (h : P.Valid b n) (hi : i < n) : P.z i ∉ P.old i := (h.reduced hi).fresh

lemma Valid.new_mem (h : P.Valid b n) (lt : i < j) (hj : j ≤ n) : P.z i ∈ P.old j := by
  apply h.subset lt hj
  rw [h.insert (lt.trans_le hj)]
  exact Finset.mem_insert_self ..

lemma Valid.distinct (h : P.Valid b n) (lt : i < j) (hj : j < n) : P.z i ≠ P.z j :=
  fun e => h.fresh hj (e ▸ h.new_mem lt hj.le)

lemma Valid.z_pos (h : P.Valid b n) (hi : i < n) : 1 < P.z i := by
  by_contra! small
  apply h.fresh hi
  apply h.subset (Nat.zero_le i) hi.le
  rw [h.init_rows]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

lemma Valid.top (h : P.Valid b n) (hi : i < n) :
    P.z i ≤ (P.product i).natDegree ∧ (P.product i).natDegree ≤ 2*P.a i := by
  refine ⟨(h.reduced hi).bound,natDegree_mul_le.trans ?_⟩
  unfold a
  have := (h.gate i hi).ord
  omega

variable [CharZero K]

theorem Valid.charge (h : P.Valid b n) (hi : i < n) (S : Directions K) :
    cost (P.old i) (P.a i) (P.z i) ≤ P.loss S i :=
  h.cost_le hi (h.pivots hi.le) (h.reduced hi).old le_rfl S

end Route

end
end MultiplicationBudget.Variations
