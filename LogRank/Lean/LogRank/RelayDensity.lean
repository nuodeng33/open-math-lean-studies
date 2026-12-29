module

public import LogRank.RelayVisible

/-! The logarithmic additive comparison survives exponentially sparse public choices and exponentially large rank bounds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Spread
variable [Fintype A] [Fintype B] {M : A → Word B → Bool}
  {S : Finset (Word B)}
variable [Fintype X] [Fintype Y] {f : X → Y → Bool}
  {l : Source n Y → A} {e : Target n X → Word B}

theorem binary (he : ∀ x y, M (l x) (e y) = test f n x y)
    (hf : (commMatrix f).rank ≤ n) (hr : (commMatrix M).rank ≤ 2^n)
    (hs : Fintype.card (Word B) ≤ 2^n*S.card) (hc : ∀ i ∈ S, Periods.price M i ≤ c) :
    detCommComplexity f ≤ 4*height (commMatrix f).rank+c := by
  rcases isEmpty_or_nonempty X with hh | hh
  · exact Computes.cost_le ⟨.leaf false,funext fun x => isEmptyElim x,Nat.zero_le _⟩
  rcases isEmpty_or_nonempty Y with hh | hh
  · exact Computes.cost_le ⟨.leaf false,funext fun x => funext fun y => isEmptyElim y,Nat.zero_le _⟩
  by_cases hn : c ≤ n
  · have hx := endpoint hr hs (cost_visible hc hn)
    exact sparse Switchboard.translations (l := l) (e := e) he (parameters n).1 (parameters n).2
      hx hs (Nat.lt_succ_self _) (fun i hi => (computes_min _).weaken (hc i hi))
  have hu : detCommComplexity f ≤ (commMatrix f).rank+1 := (computes_rank_succ f).cost_le
  omega

def exception (M : A → Word B → Bool) (d h : ℕ) :=
  univ.filter fun i => h + Periods.price M i < d

theorem almost_all (he : ∀ x y, M (l x) (e y) = test f n x y)
    (hf : (commMatrix f).rank ≤ n) (hr : (commMatrix M).rank ≤ 2^n) :
    2^n * (exception M (detCommComplexity f) (4*height (commMatrix f).rank)).card <
      Fintype.card (Word B) := by
  let E := exception M (detCommComplexity f) (4*height (commMatrix f).rank)
  by_contra! h
  have hp : E.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le h))
  obtain ⟨i,hi,hm⟩ := E.exists_max_image (Periods.price M) hp
  exact (mem_filter.mp hi).2.not_ge (binary he hf hr h hm)

end LogRank.Relay
