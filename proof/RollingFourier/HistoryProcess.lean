module
public import RollingFourier.SupportCount

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

/-- The actual rolling level history: every candidate coin is observed,
and exactly the tried proposals (including rejected ones) are revealed
in order. The acceptance policy is a function of the whole revealed
history and the currently revealed proposal. -/
structure RevealedHistory (A : Type) where
  coins : List Bool
  proposals : List A
  accepted : ℕ
  retained : Finset ℕ

def RevealedHistory.empty {A : Type} : RevealedHistory A :=
  ⟨[],[],0,∅⟩

def RevealedHistory.advance {A : Type} (W : ℕ)
    (permitted : RevealedHistory A → A → Bool)
    (nextCoin : Bool) (nextProposal : A) (s : RevealedHistory A) : RevealedHistory A :=
  if s.accepted < W ∧ nextCoin = true then
    ⟨s.coins ++ [nextCoin],s.proposals ++ [nextProposal],
      s.accepted + (if permitted s nextProposal then 1 else 0),
      if permitted s nextProposal then insert s.proposals.length s.retained else s.retained⟩
  else ⟨s.coins ++ [nextCoin],s.proposals,s.accepted,s.retained⟩

def revealHistory {A : Type} (W : ℕ) (permitted : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) : ℕ → RevealedHistory A
  | 0 => RevealedHistory.empty
  | i+1 =>
      let s := revealHistory W permitted coin proposal i
      s.advance W permitted (coin i) (proposal s.proposals.length)

/-- Every candidate consumes one coin, but only a trial before quota
consumes one proposal. The number consumed is at most the candidates
already visited. -/
theorem revealed_lengths {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (i : ℕ) :
    let h := revealHistory W allowed coin proposal i
    h.coins.length = i ∧ h.proposals.length ≤ i ∧ h.accepted ≤ W := by
  induction i with
  | zero => simp [revealHistory,RevealedHistory.empty]
  | succ i ih =>
    let h := revealHistory W allowed coin proposal i
    have hcoin : h.coins.length = i := ih.1
    have hprop : h.proposals.length ≤ i := ih.2.1
    have hacc : h.accepted ≤ W := ih.2.2
    change (h.advance W allowed (coin i) (proposal h.proposals.length)).coins.length = i+1 ∧
      (h.advance W allowed (coin i) (proposal h.proposals.length)).proposals.length ≤ i+1 ∧
      (h.advance W allowed (coin i) (proposal h.proposals.length)).accepted ≤ W
    unfold RevealedHistory.advance
    split
    · split <;> simp_all
    · simp_all; omega

/-- The amount of proposal information revealed is monotone in
candidate time; no hidden proposal becomes unobserved. -/
lemma revealed_proposals_mono {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (i : ℕ) :
    (revealHistory W allowed coin proposal i).proposals.length ≤
      (revealHistory W allowed coin proposal (i+1)).proposals.length := by
  simp only [revealHistory,RevealedHistory.advance]
  split <;> simp

/-- Deferred decisions at the deterministic algorithm level. If two
supplied streams agree on all previously used coin and proposal
coordinates, then their entire current histories coincide. In
particular the next unread proposal was not used to choose the
current state, cost, quota indicator or forbidden lists. -/
theorem history_depends_only_on_revealed {A : Type} (W : ℕ)
    (allowed : RevealedHistory A → A → Bool)
    (coin coin' : ℕ → Bool) (proposal proposal' : ℕ → A) (i : ℕ)
    (hcoin : ∀ j < i, coin j = coin' j)
    (hprop : ∀ j < (revealHistory W allowed coin proposal i).proposals.length,
      proposal j = proposal' j) :
    revealHistory W allowed coin proposal i = revealHistory W allowed coin' proposal' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    set s := revealHistory W allowed coin proposal i
    have hpmono := revealed_proposals_mono W allowed coin proposal i
    have hs : s = revealHistory W allowed coin' proposal' i :=
      ih (fun j hj => hcoin j (by omega)) (fun j hj => hprop j (hj.trans_le hpmono))
    have hc := hcoin i (Nat.lt_succ_self i)
    change s.advance W allowed (coin i) (proposal s.proposals.length) =
      (revealHistory W allowed coin' proposal' i).advance W allowed (coin' i)
        (proposal' (revealHistory W allowed coin' proposal' i).proposals.length)
    rw [← hs,← hc]
    unfold RevealedHistory.advance
    by_cases h : s.accepted < W ∧ coin i=true
    · have hlen : s.proposals.length <
          (revealHistory W allowed coin proposal (i+1)).proposals.length := by
        change _ < (s.advance W allowed (coin i) (proposal s.proposals.length)).proposals.length
        simp [RevealedHistory.advance,h]
      have hnext := hprop s.proposals.length hlen
      simp [h,hnext]
    · simp [h]

/-- The recorded coin list is exactly the supplied prefix, not just
a list of the same length. -/
theorem revealed_coin_values {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (i : ℕ) :
    ∀ (j : ℕ) (hj : j < (revealHistory W allowed coin proposal i).coins.length),
      (revealHistory W allowed coin proposal i).coins[j]'hj = coin j := by
  induction i with
  | zero => intro j hj; simp [revealHistory,RevealedHistory.empty] at hj
  | succ i ih =>
    set s := revealHistory W allowed coin proposal i
    have hlen : s.coins.length = i := (revealed_lengths W allowed coin proposal i).1
    have hcoins : (revealHistory W allowed coin proposal (i+1)).coins = s.coins ++ [coin i] := by
      change (s.advance W allowed (coin i) (proposal s.proposals.length)).coins = _
      unfold RevealedHistory.advance
      split <;> rfl
    intro j hj
    by_cases h : j < i
    · have hj' : j < s.coins.length := by omega
      simpa [hcoins,List.getElem_append_left hj'] using ih j hj'
    · have jj : j = i := by rw [hcoins,List.length_append] at hj; simp [hlen] at hj; omega
      subst j
      simp [hcoins,List.getElem_append_right,hlen]

/-- The revealed proposal list is likewise exactly the prefix up to
the number of trials actually attempted. Rejected proposals are
included in this prefix. -/
theorem revealed_proposal_values {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (i : ℕ) :
    ∀ (j : ℕ) (hj : j < (revealHistory W allowed coin proposal i).proposals.length),
      (revealHistory W allowed coin proposal i).proposals[j]'hj = proposal j := by
  induction i with
  | zero => intro j hj; simp [revealHistory,RevealedHistory.empty] at hj
  | succ i ih =>
    set s := revealHistory W allowed coin proposal i
    by_cases h : s.accepted < W ∧ coin i=true
    · have hprops : (revealHistory W allowed coin proposal (i+1)).proposals =
          s.proposals ++ [proposal s.proposals.length] := by
        change (s.advance W allowed (coin i) (proposal s.proposals.length)).proposals = _
        simp [RevealedHistory.advance,h]
      intro j hj
      by_cases hj' : j < s.proposals.length
      · simpa [hprops,List.getElem_append_left hj'] using ih j hj'
      · have he : j=s.proposals.length := by rw [hprops,List.length_append] at hj; simp at hj; omega
        subst j
        simp [hprops,List.getElem_append_right]
    · have hprops : (revealHistory W allowed coin proposal (i+1)).proposals = s.proposals := by
        change (s.advance W allowed (coin i) (proposal s.proposals.length)).proposals = _
        simp [RevealedHistory.advance,h]
      intro j hj
      have hj' : j < s.proposals.length := by rwa [hprops] at hj
      simpa [hprops] using ih j hj'

/-- Every nonempty actual history event is a cylinder fixing only
the already revealed coordinates of the supplied coin and proposal
streams. This is the key measurable-history fact for adaptive
next-unread-proposal sampling. -/
theorem revealed_history_cylinder {A : Type} (W : ℕ)
    (allowed : RevealedHistory A → A → Bool)
    (coin coin' : ℕ → Bool) (proposal proposal' : ℕ → A) (i : ℕ) :
    revealHistory W allowed coin proposal i = revealHistory W allowed coin' proposal' i ↔
      (∀ j < i, coin j = coin' j) ∧
      (∀ j < (revealHistory W allowed coin proposal i).proposals.length,
        proposal j = proposal' j) := by
  constructor
  · intro h
    constructor
    · intro j hj
      have hlen := (revealed_lengths W allowed coin proposal i).1
      rw [← revealed_coin_values W allowed coin proposal i j (by rwa [hlen])]
      have H := revealed_coin_values W allowed coin' proposal' i j
        (by rw [← h,hlen]; exact hj)
      simpa only [h] using H
    · intro j hj
      rw [← revealed_proposal_values W allowed coin proposal i j hj]
      have H := revealed_proposal_values W allowed coin' proposal' i j (by rwa [← h])
      simpa only [h] using H
  · rintro ⟨hc,hp⟩
    exact history_depends_only_on_revealed W allowed coin coin' proposal proposal' i hc hp

/-- Every retained index is an actual read proposal index, and the
retained support has exactly the accepted count. Duplicated values do
not alter this invariant because proposal positions, not values, are
retained. -/
theorem revealed_retention {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (i : ℕ) :
    let h := revealHistory W allowed coin proposal i
    h.retained ⊆ Finset.range h.proposals.length ∧ h.retained.card = h.accepted := by
  induction i with
  | zero => simp [revealHistory,RevealedHistory.empty]
  | succ i ih =>
    set s := revealHistory W allowed coin proposal i
    have hsub : s.retained ⊆ Finset.range s.proposals.length := ih.1
    have hcard : s.retained.card = s.accepted := ih.2
    have hfresh : s.proposals.length ∉ s.retained := fun h => (lt_irrefl _) (mem_range.1 (hsub h))
    change (s.advance W allowed (coin i) (proposal s.proposals.length)).retained ⊆
      range (s.advance W allowed (coin i) (proposal s.proposals.length)).proposals.length ∧
      (s.advance W allowed (coin i) (proposal s.proposals.length)).retained.card =
      (s.advance W allowed (coin i) (proposal s.proposals.length)).accepted
    unfold RevealedHistory.advance
    by_cases h : s.accepted < W ∧ coin i = true
    · simp only [ite_eq_left h]
      by_cases hp : allowed s (proposal s.proposals.length) = true
      · simp only [hp, ↓reduceIte, List.length_append, List.length_singleton,
          Finset.card_insert_of_notMem hfresh, hcard, and_true]
        exact insert_subset_iff.2 ⟨mem_range.2 (Nat.lt_succ_self _),hsub.trans (range_subset_range.2 (Nat.le_succ _))⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton, hcard, add_zero, and_true]
        exact hsub.trans (range_subset_range.2 (Nat.le_succ _))
    · simp only [h, ↓reduceIte, hsub, hcard, and_self]

/-- The accepted count is nondecreasing. -/
lemma revealed_accept_mono {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (i : ℕ) :
    (revealHistory W allowed coin proposal i).accepted ≤
      (revealHistory W allowed coin proposal (i+1)).accepted := by
  change _ ≤ (RevealedHistory.advance W allowed (coin i)
    (proposal (revealHistory W allowed coin proposal i).proposals.length)
    (revealHistory W allowed coin proposal i)).accepted
  unfold RevealedHistory.advance
  split <;> simp

/-- If a quota remains unfilled then every successful trial coin in
the visited prefix was consumed, so the attempted-proposal count is
the raw coin count. -/
theorem revealed_unfilled_coin_count {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (i : ℕ)
    (hunfilled : (revealHistory W allowed coin proposal i).accepted < W) :
    (revealHistory W allowed coin proposal i).proposals.length =
      ∑ j ∈ range i, if coin j then 1 else 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    set s := revealHistory W allowed coin proposal i
    have hprev : s.accepted < W :=
      (revealed_accept_mono W allowed coin proposal i).trans_lt hunfilled
    have H : s.proposals.length = ∑ j ∈ range i, if coin j then 1 else 0 := ih hprev
    change (s.advance W allowed (coin i) (proposal s.proposals.length)).proposals.length = _
    rw [sum_range_succ]
    cases hc : coin i <;> simp [RevealedHistory.advance,hprev,H]

/-- Actual history process fills the quota if the supplied coin count
is ≥3W/2 and the actual number of rejects is <W/2. The proposed prefix
and retained list are recovered from the same history, so no premise
asserting the existence of a full accepted list has been added. -/
theorem revealed_quota_filled {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (i : ℕ)
    (hcoins : 3*W ≤ 2*(∑ j ∈ range i, if coin j then 1 else 0))
    (hreject : 2*((revealHistory W allowed coin proposal i).proposals.length-
        (revealHistory W allowed coin proposal i).accepted) < W) :
    (revealHistory W allowed coin proposal i).accepted = W := by
  set s := revealHistory W allowed coin proposal i
  have hle : s.accepted ≤ W := (revealed_lengths W allowed coin proposal i).2.2
  have hi := revealed_retention W allowed coin proposal i
  have hpa : s.accepted ≤ s.proposals.length := by
    have H := card_le_card hi.1
    simpa [hi.2] using H
  by_contra! h
  have hlt : s.accepted < W := by omega
  have H := revealed_unfilled_coin_count W allowed coin proposal i hlt
  change s.proposals.length = _ at H
  change 2*(s.proposals.length-s.accepted) < W at hreject
  change s.accepted ≠ W at h
  omega

def RevealedHistory.rejected {A : Type} (h : RevealedHistory A) : ℕ :=
  h.proposals.length - h.accepted

/-- The actual next rejected-count increment is precisely the
indicator of active quota, successful trial coin, and forbidden
next proposal. This follows from the counter/history update rather
than from a stochastic independence assumption. -/
theorem revealed_rejection_increment {A : Type} (W : ℕ)
    (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (i : ℕ) :
    let h := revealHistory W allowed coin proposal i
    (revealHistory W allowed coin proposal (i+1)).rejected-h.rejected =
      if h.accepted < W ∧ coin i = true ∧ allowed h (proposal h.proposals.length) = false
      then 1 else 0 := by
  set h := revealHistory W allowed coin proposal i
  have H := revealed_retention W allowed coin proposal i
  have hle : h.accepted ≤ h.proposals.length := by
    have hh := card_le_card H.1
    simpa [H.2] using hh
  change (h.advance W allowed (coin i) (proposal h.proposals.length)).rejected - h.rejected = _
  unfold RevealedHistory.rejected RevealedHistory.advance
  by_cases hs : h.accepted < W ∧ coin i = true
  · cases hp : allowed h (proposal h.proposals.length)
    · simp [hs]; omega
    · simp [hs]
  · have hneg : ¬(h.accepted < W ∧ coin i = true ∧ allowed h (proposal h.proposals.length) = false) := by
      rintro ⟨h1, h2, _⟩; exact hs ⟨h1, h2⟩
    simp [hs, hneg]

end
end MultiplicationBudget.RollingFourier
