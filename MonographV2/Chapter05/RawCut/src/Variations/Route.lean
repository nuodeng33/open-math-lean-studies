module

public import Variations.Codimension

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open ReverseBounds BudgetAsymptotics.Circuit

/-- Positions are zero-based. The product at i uses registers in V i
and enlarges their span to V (i+1). Data after the last position are ignored. -/
structure Route (K : Type) [Field K] where
  V : ℕ → Space K
  f : ℕ → K[X]
  g : ℕ → K[X]

variable {K : Type} [Field K] {b n i j : ℕ} {V : Space K} {p q : K[X]}

namespace Route

def product (P : Route K) (i : ℕ) := P.f i * P.g i

structure ValidAt (P : Route K) (b i : ℕ) : Prop where
  left : P.f i ∈ P.V i
  right : P.g i ∈ P.V i
  ord : (P.g i).natDegree ≤ (P.f i).natDegree
  bound : (P.product i).natDegree ≤ b
  fresh : P.product i ∉ P.V i
  next : P.V (i+1) = adjoin (P.V i) (P.product i)

structure Valid (P : Route K) (b n : ℕ) : Prop where
  init : P.V 0 = inputs K
  gate : ∀ i, i < n → P.ValidAt b i

def put (P : Route K) (n : ℕ) (p q : K[X]) : Route K where
  V := Function.update P.V (n+1) (adjoin (P.V n) (p*q))
  f := Function.update P.f n p
  g := Function.update P.g n q

variable {P : Route K}

lemma append (h : P.Valid b n) (hp : p ∈ P.V n) (hq : q ∈ P.V n)
    (ord : q.natDegree ≤ p.natDegree) (le : (p*q).natDegree ≤ b) (out : p*q ∉ P.V n) :
    (P.put n p q).Valid b (n+1) := by
  constructor
  · simpa [put] using h.init
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
  · have hv := h.gate i lt
    constructor <;> simp only [product,put,Function.update_of_ne lt.ne,
      Function.update_of_ne (show i+1 ≠ n+1 by omega),Function.update_of_ne (show i ≠ n+1 by omega)]
    · exact hv.left
    · exact hv.right
    · exact hv.ord
    · exact hv.bound
    · exact hv.fresh
    exact hv.next
  constructor <;> simp [put,product,hp,hq,ord,le,out]

theorem exists_route (h : History b n V) :
    ∃ P : Route K, P.Valid b n ∧ P.V n = V := by
  induction h with
  | start =>
    exact ⟨⟨fun _ => inputs K,fun _ => 0,fun _ => 0⟩,⟨rfl,fun i hi => by omega⟩,rfl⟩
  | @step n V p q _ hp hq le out ih =>
    obtain ⟨P,hP,rfl⟩ := ih
    rcases le_total q.natDegree p.natDegree with ord|ord
    · exact ⟨_,append hP hp hq ord le out,by simp [put]⟩
    rw [mul_comm] at le out ⊢
    exact ⟨_,append hP hq hp ord le out,by simp [put]⟩

lemma Valid.history (h : P.Valid b n) (hi : i ≤ n) : History b i (P.V i) := by
  induction i with
  | zero => rw [h.init]; exact .start
  | succ i ih =>
    have gate := h.gate i hi
    rw [gate.next]
    exact (ih (by omega)).step gate.left gate.right gate.bound gate.fresh

lemma Valid.mono (h : P.Valid b n) (hij : i ≤ j) (hj : j ≤ n) : P.V i ≤ P.V j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [(h.gate j hj).next]
    exact (ih (by omega)).trans le_sup_left

lemma Valid.product_mem (h : P.Valid b n) (hij : i < j) (hj : j ≤ n) :
    P.product i ∈ P.V j := by
  apply h.mono hij hj
  rw [(h.gate i (hij.trans_le hj)).next]
  exact new_mem _ _

end Route

end
end MultiplicationBudget.Variations
