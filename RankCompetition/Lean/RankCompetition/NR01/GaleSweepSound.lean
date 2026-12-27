module

public import RankCompetition.NR01.GaleSweepPair

/-!
Removing the first pivot cannot delete a genuine cycle. Fewer than 25 remaining indices contradict injectivity. The two statements combine all finite checks without any additional assumption on a route.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

open Bits

variable {E : Board} {L i j k l t r : ℕ} {X : ℕ → ℕ}
variable {d : Raw.Deck} {s : Raw.State} {p : Raw.Plan}

def Impossible (E : Board) := ∀ L X, Route E L X → Around E L X → False

theorem descend (H : Route E L X) (ha : Around E L X) (F : Fits E p.deck)
    (hp : allRejected p) {v : ℕ} (hv : Live X L 0 v)
    {ys : List Raw.Pivot} (hc : Raw.chain p.deck (Raw.run p 28) v ys) : False := by
  induction ys generalizing v with
  | nil =>
    have h := hv.count H
    rw [Raw.chain,count_eq,decide_eq_true_eq] at hc
    have := H.low
    omega
  | cons a ys ih =>
    rw [Raw.chain,Bool.and_eq_true] at hc
    refine ih ?_ hc.2
    intro i h₀ hi
    exact live_remove (H.bound hi) (hv i h₀ hi) (miss_pivot H ha F hp hv hc.1 hi)

theorem sound (F : Fits E p.deck) (hp : allRejected p) {ys : List Raw.Pivot}
    (hs : Raw.checked p ys) : Impossible E := by
  intro L X H ha
  refine descend H ha F hp ?_ hs
  intro j _ hj
  have h := get_bit (show 0 < 196 by decide) (rep 196 p.deck.size) (X j)
  have he : X j < p.deck.size := by rw [F.size];exact H.valid _ hj
  rw [add_zero,get_rep (by decide) he] at h
  exact h.symm.trans (by decide)

theorem certified (E : Board) (p : Raw.Plan) (ys : List Raw.Pivot)
    (h : (compare E p.deck && allRejected p) = true) (hs : Raw.checked p ys) : Impossible E := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  exact sound (verified ha) hb hs

end RankCompetition.NR01.Gale.Sweep
