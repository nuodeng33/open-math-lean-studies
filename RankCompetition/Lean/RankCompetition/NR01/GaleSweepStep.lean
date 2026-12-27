module

public import RankCompetition.NR01.GaleSweepState

/-!
Every move on a true route is examined. Neither the ordered cut test nor the remaining vertex count can reject that move.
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

theorem AtStep.extend (H : Route E L X) (F : Fits E d)
    (T : AtStep E L X t s) (ht : t+1 < L)
    {f : ℕ} (hj : Raw.dst f = X (t+1))
    (ha : Raw.pos f = lhs E X t) (hb : Raw.neg f = rhs E X t) :
    AtStep E L X (t+1) (Raw.step d s t f) := by
  refine ⟨ht,T.start,hj,?_,?_,?_⟩
  · change Live X L (t+1+1) (Raw.stay d s f)
    rw [Raw.stay,hj]
    exact live_preserved F H T ht ha
  · have he : trace (Raw.step d s t f) =
        advance (trace s) (lhs E X t) (rhs E X t) := by
      rw [← ha,← hb]
      rfl
    rw [he]
    exact T.signs.step
  change Prefix E X (t+1) (Raw.write d s.word s.last (Raw.dst f) t)
  rw [T.last,hj,F.add (H.valid t T.here) (H.valid _ ht)]
  exact T.letters.next H T.here

theorem AtStep.proceed (H : Route E L X) (F : Fits E d)
    (T : AtStep E L X t s) (ht : t+1 < L)
    {f : ℕ} (hj : Raw.dst f = X (t+1))
    (ha : Raw.pos f = lhs E X t) (hb : Raw.neg f = rhs E X t)
    {next : Raw.State → Bool} (hc : Raw.tryStep d t s next f) :
    next (Raw.step d s t f) := by
  have hf : Raw.isFree s.live (Raw.dst f) = true := by
    rw [hj]
    exact T.tail _ le_rfl ht
  have hz : s.three &&& Raw.neg f = 0 := by
    rw [hb]
    exact T.signs.open_edge H T.here
  have hc' := (T.extend H F ht hj ha hb).tail.count H
  change L-(t+1+1) ≤ amount (Raw.stay d s f) at hc'
  have hx : ¬ Raw.count (Raw.stay d s f) < 23-t := by
    rw [count_eq]
    have := H.low
    omega
  simpa only [Raw.tryStep,hf,hz,Bool.not_true, bne_self_eq_false,
    decide_eq_false hx,Bool.false_or] using hc

theorem AtStep.branch (H : Route E L X) (F : Fits E p.deck)
    (T : AtStep E L X t s) (ht : t+1 < L)
    {next : Raw.State → Bool} (h : Raw.expand p t s next) :
    ∃ z, AtStep E L X (t+1) z ∧ next z := by
  obtain ⟨k,hk,hm⟩ := H.go t T.here
  obtain ⟨hj,ha,hb⟩ := F.edge H T.here hk hm
  have hc := run_five (Bool.and_eq_true_iff.mp h).2 hk
  rw [T.last] at hc
  exact ⟨_,T.extend H F ht hj ha hb,T.proceed H F ht hj ha hb hc⟩

end RankCompetition.NR01.Gale.Sweep
