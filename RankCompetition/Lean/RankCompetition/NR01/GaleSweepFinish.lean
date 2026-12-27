module

public import RankCompetition.NR01.GaleSweepStep

/-!
The only possible closing words have a verified rectangular obstruction. The finite recursion then excludes every partial state that follows an actual route.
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

theorem AtStep.closing (H : Route E L X) (F : Fits E p.deck) (hp : allRejected p)
    (T : AtStep E L X t s) (ht : t+1 = L)
    (hc : Raw.check p s t) : False := by
  have hlow := H.low
  simp only [Raw.check,decide_eq_false (by omega : ¬ t < 24),
    Bool.false_or,Bool.or_eq_true] at hc
  rcases hc with h|h
  · obtain ⟨k,hk,hm⟩ := H.go t T.here
    obtain ⟨hj,_,hb⟩ := F.edge H T.here hk hm
    have h₁ : Raw.dst (entry p.deck s.last k) = s.start := by
      rw [T.last,hj,ht,H.final,T.start]
    have h₂ : s.three &&& Raw.neg (entry p.deck s.last k) = 0 := by
      rw [T.last,hb]
      exact T.signs.open_edge H T.here
    have hy := run_five
      (g:=fun a => Raw.dst (entry p.deck s.last a) != s.start ||
        (s.three &&& Raw.neg (entry p.deck s.last a)) != 0) h hk
    simp [h₁,h₂] at hy
  obtain ⟨a,ha,he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,beq_iff_eq] at he
  have hw := he.2
  rw [Raw.dual,T.start,T.last,F.tile _ (H.valid t T.here),
    F.tile _ (H.valid 0 (by omega))] at hw
  exact none_listed H hp (T.letters.finish H ht) ha (he.1.trans ht) hw

theorem AtStep.reject (H : Route E L X) (F : Fits E p.deck) (hp : allRejected p)
    (T : AtStep E L X t s) {u : ℕ} (hu : u+t = 30)
    (hr : Raw.run p u s) : False := by
  induction u generalizing t s with
  | zero => exact Bool.false_ne_true hr
  | succ u ih =>
    rw [Raw.run,show 29-u=t by omega] at hr
    rcases (show t+1 ≤ L from T.here).eq_or_lt with he|he
    · exact T.closing H F hp he (Bool.and_eq_true_iff.mp hr).1
    obtain ⟨z,hz,hb⟩ := T.branch H F he hr
    exact ih hz (by omega) hb

end RankCompetition.NR01.Gale.Sweep
