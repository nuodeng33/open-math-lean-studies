module

public import LogRank.RelayBounds

/-! A polynomial-rank test resists every binary completion of rank up to the stated exponential. One rank-preserving completion matches to logarithmic cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Spread

def Hard (F : U → V → Bool) (n d h : ℕ) :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (M : A → Word B → Bool)
    (l : U → A) (e : V → Word B), (∀ x y, M (l x) (e y) = F x y) →
    (commMatrix M).rank ≤ 2^n →
    2^n * (exception M d h).card < Fintype.card (Word B)

def Match [Fintype U] [Fintype V] (F : U → V → Bool) (n c : ℕ) :=
  (∀ x y, pad F x (unit y) = F x y) ∧
  (commMatrix (pad F)).rank = (commMatrix F).rank ∧ (commMatrix F).rank ≤ 2^n ∧
  (∀ i, Periods.price (pad F) i ≤ c)

theorem matched [Fintype U] [Fintype V] (F : U → V → Bool)
    (hr : (commMatrix F).rank ≤ 2^n) (hc : detCommComplexity F + 3 ≤ c) : Match F n c := by
  obtain ⟨hh,hs,_,hu⟩ := completion F
  exact ⟨hh,hs,hr,fun t => (hu t).trans (by omega)⟩

theorem uniform :
    ∃ a p c N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool), (commMatrix f).rank ≤ n →
        let F := test f n
        (commMatrix f).rank ≤ (commMatrix F).rank ∧ (commMatrix F).rank ≤ a*n^p ∧
        detCommComplexity f ≤ detCommComplexity F ∧
        detCommComplexity F ≤ detCommComplexity f + c*height n ∧
        Hard F n (detCommComplexity f) (4*height (commMatrix f).rank) ∧
        Match F n (detCommComplexity f + c*height n) := by
  obtain ⟨a,p,c,N,hN,hu⟩ := manageable
  refine ⟨a,p,c,N,hN,?_⟩
  intro n hn X Y _ _ f hr
  obtain ⟨ha,hb,hc⟩ := hu n hn
  obtain ⟨hl,hk,he,hg⟩ := test_cost f n hr
  exact ⟨hl,hk.trans ha,he,by omega,fun _ _ _ h ht => almost_all h hr ht,
    matched _ (hk.trans (ha.trans hb)) (by omega)⟩

end LogRank.Relay
