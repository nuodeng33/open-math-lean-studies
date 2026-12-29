module

public import LogRank.FrontierTerminal

/-! A cheaper subproblem repays the cost of finding its strip, including its price label. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


def Short (X : Type) [Fintype X] (n : ℕ) := Fintype.card X < 2^(base n+1)

def Bound {X Y : Type} [Fintype X] (f : X → Y → Bool) (n k : ℕ) :=
  4*(detCommComplexity f:ℝ) ≤ pot n k + 4*endCost n

def Earlier (n k : ℕ) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (g : I → J → Bool), Short I n → Short J n →
    Savings g n → (commMatrix g).rank < k → Bound g n (commMatrix g).rank

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem swap_cost (f : X → Y → Bool) :
    detCommComplexity (Function.swap f) = detCommComplexity f :=
  le_antisymm (computes_min f).swap.cost_le (computes_min (Function.swap f)).swap.cost_le

omit [Fintype Y] in
theorem not_wide (hx : Short X n) (hh : d + 3*width n < detCommComplexity f) :
    ¬ WideChoice f (cap n) d := by
  intro h
  have hg := h.bound hx (tier_bound n) (tag n)
  unfold width at hh
  omega

theorem Far.charge (he : Earlier n k) (hx : Short X n) (hy : Short Y n)
    (hs : Savings f n) (hk : k ≤ 2^n)
    (hd : detCommComplexity f ≤ d+3*width n+1) (h : Far f n d k) :
    Bound f n k := by
  obtain ⟨T,j,c,ht,hj,hh,hu⟩ := h
  have ha : Short ↥T n := by
    unfold Short
    rw [Fintype.card_coe]
    exact (card_le_univ T).trans_lt hx
  have hb := he (strip f T) ha hy (hs.pull Subtype.val id) (ht.trans_lt hj)
  have h₁ : (detCommComplexity f:ℝ) ≤ detCommComplexity (strip f T)+c+3*width n := by
    exact_mod_cast (show detCommComplexity f ≤ detCommComplexity (strip f T)+c+3*width n by omega)
  unfold Bound at hb ⊢
  linarith only [hb,h₁,hh.fall ht hk]

end LogRank.Frontier
