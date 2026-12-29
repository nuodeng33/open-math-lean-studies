module

public import LogRank.PolarRestriction

/-! The same exceptional set handles both an additive rank term and a factor-three bound on the price of public differences. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Spread

variable [Fintype A] [Fintype B] {M : A → Word B → Bool}
  {S : Finset (Word B)}
variable [Fintype X] [Fintype Y] {f : X → Y → Bool}
  {l : Source n Y → A} {e : Target n X → Word B}

def budget (r c : ℕ) := c + 2*min c (Nat.log 2 r)

theorem sparse_price (he : ∀ x y, M (l x) (e y) = test f n x y)
    (hf : (commMatrix f).rank ≤ n) (hr : (commMatrix M).rank ≤ 2^n)
    (hs : Fintype.card (Word B) ≤ 2^n*S.card) (hc : ∀ i ∈ S, Periods.price M i ≤ c) :
    detCommComplexity f ≤ budget (commMatrix f).rank c := by
  by_cases hn : c ≤ n
  · have hx := endpoint hr hs (cost_visible hc hn)
    exact fifteen (of_typical (sparse_typical Switchboard.translations (l := l) (e := e) he
      (parameters n).1 (parameters n).2 hx.covers hs (Nat.lt_succ_self _)
      (fun i hi => (computes_min _).weaken (hc i hi))))
  have hu : detCommComplexity f ≤ (commMatrix f).rank+1 := (computes_rank_succ f).cost_le
  unfold budget
  omega

def cheap (M : A → Word B → Bool) (r d : ℕ) :=
  univ.filter fun i => budget r (Periods.price M i) < d

theorem shifts (he : ∀ x y, M (l x) (e y) = test f n x y)
    (hf : (commMatrix f).rank ≤ n) (hr : (commMatrix M).rank ≤ 2^n) :
    2^n * (cheap M (commMatrix f).rank (detCommComplexity f)).card <
      Fintype.card (Word B) := by
  let E := cheap M (commMatrix f).rank (detCommComplexity f)
  by_contra! h
  have hp : E.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le h))
  obtain ⟨i,hi,hm⟩ := E.exists_max_image (Periods.price M) hp
  exact (mem_filter.mp hi).2.not_ge (sparse_price he hf hr h hm)

end LogRank.Polar
