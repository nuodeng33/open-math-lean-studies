module
public import RollingFourier.HistoryProcess
public import RollingFourier.ActualReplay

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

def rawCoinCount (coin : ℕ → Bool) (i : ℕ) : ℕ := ∑ j∈range i, if coin j then 1 else 0

def acceptedEvent {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (i : ℕ) : Prop :=
  let h := revealHistory W allowed coin proposal i
  h.accepted<W ∧ coin i=true ∧ allowed h (proposal h.proposals.length)=true

theorem retained_iff_accepted_event {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (N j : ℕ) :
    j∈(revealHistory W allowed coin proposal N).retained ↔
      ∃ i<N, acceptedEvent W allowed coin proposal i ∧ rawCoinCount coin i=j := by
  classical
  induction N with
  | zero => simp [revealHistory,RevealedHistory.empty]
  | succ N ih =>
    set h := revealHistory W allowed coin proposal N
    have hstep : (revealHistory W allowed coin proposal (N+1)).retained =
        if acceptedEvent W allowed coin proposal N then insert (rawCoinCount coin N) h.retained else h.retained := by
      change (h.advance W allowed (coin N) (proposal h.proposals.length)).retained = _
      unfold RevealedHistory.advance
      by_cases H : h.accepted < W ∧ coin N = true
      · have Hcount : h.proposals.length = rawCoinCount coin N := revealed_unfilled_coin_count W allowed coin proposal N H.1
        cases Hp : allowed h (proposal h.proposals.length)
        · have hne : ¬ acceptedEvent W allowed coin proposal N := by
            intro ⟨_, _, h3⟩
            change allowed h (proposal h.proposals.length) = true at h3
            rw [Hp] at h3; contradiction
          simp [H, hne]
        · have hev : acceptedEvent W allowed coin proposal N := ⟨H.1, H.2, Hp⟩
          simp [H, hev, Hcount]
      · have hne : ¬ acceptedEvent W allowed coin proposal N := fun ⟨h1, h2, _⟩ => H ⟨h1, h2⟩
        simp [H, hne]
    rw [hstep]
    by_cases H : acceptedEvent W allowed coin proposal N
    · simp only [H, ↓reduceIte, mem_insert]
      change (j=rawCoinCount coin N ∨ j∈(revealHistory W allowed coin proposal N).retained) ↔ _
      rw [ih]
      constructor
      · rintro (he|⟨i,hi,haccept,hcount⟩)
        · exact ⟨N,by omega,H,he.symm⟩
        · exact ⟨i,by omega,haccept,hcount⟩
      · rintro ⟨i,hi,haccept,hcount⟩
        by_cases he : i=N
        · subst i; exact Or.inl hcount.symm
        · exact Or.inr ⟨i,by omega,haccept,hcount⟩
    · simp only [H, ↓reduceIte]
      change j∈(revealHistory W allowed coin proposal N).retained ↔ _
      rw [ih]
      constructor
      · rintro ⟨i,hi,ha,hc⟩; exact ⟨i,by omega,ha,hc⟩
      · rintro ⟨i,hi,ha,hc⟩
        have he : i≠N := by intro he; subst i; exact H ha
        exact ⟨i,by omega,ha,hc⟩

lemma rawCoinCount_mono (coin : ℕ → Bool) : Monotone (rawCoinCount coin) := by
  intro i j hij
  unfold rawCoinCount
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hij) (fun _ _ _ => Nat.zero_le _)

lemma rawCoinCount_true_injective (coin : ℕ → Bool) {i j : ℕ}
    (hi : coin i=true) (hj : coin j=true) (H : rawCoinCount coin i=rawCoinCount coin j) : i=j := by
  have hstep (k : ℕ) (hk : coin k=true) : rawCoinCount coin (k+1)=rawCoinCount coin k+1 := by
    unfold rawCoinCount
    rw [sum_range_succ]
    simp [hk]
  by_contra! h
  rcases lt_or_gt_of_ne h with hlt|hlt
  · have hm := rawCoinCount_mono coin (show i + 1 ≤ j by omega)
    rw [hstep i hi] at hm
    omega
  · have hm := rawCoinCount_mono coin (show j + 1 ≤ i by omega)
    rw [hstep j hj] at hm
    omega

/-- A true coin at a specified past candidate has its proposal position
in the actual retained set iff that exact trial was accepted. -/
theorem past_coin_retained_iff {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (N i : ℕ) (hi : i<N) (hc : coin i=true) :
    rawCoinCount coin i∈(revealHistory W allowed coin proposal N).retained ↔
      acceptedEvent W allowed coin proposal i := by
  rw [retained_iff_accepted_event]
  constructor
  · rintro ⟨j,hj,ha,he⟩
    have hcoin : coin j=true := ha.2.1
    have H := rawCoinCount_true_injective coin hcoin hc he
    rwa [H] at ha
  · intro ha; exact ⟨i,hi,ha,rfl⟩
def historyRawCount {A : Type} (h : RevealedHistory A) (i : ℕ) : ℕ :=
  ∑ j∈range i, if h.coins[j]?=some true then 1 else 0

def historyAction {A : Type} (h : RevealedHistory A) (x y : A → ℕ) (i : ℕ) : Option (ℕ×ℕ) :=
  if h.coins[i]?=some true ∧ historyRawCount h i∈h.retained then
    (h.proposals[historyRawCount h i]?).map (fun a => (x a,y a)) else none

lemma revealed_coin_option {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (N i : ℕ) (hi : i<N) :
    (revealHistory W allowed coin proposal N).coins[i]?=some (coin i) := by
  have H : i<(revealHistory W allowed coin proposal N).coins.length := by
    rw [(revealed_lengths W allowed coin proposal N).1]; exact hi
  rw [List.getElem?_eq_getElem H,revealed_coin_values]

lemma revealed_history_rawCount {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (N i : ℕ) (hi : i≤N) :
    historyRawCount (revealHistory W allowed coin proposal N) i=rawCoinCount coin i := by
  unfold historyRawCount rawCoinCount
  apply sum_congr rfl
  intro j hj
  rw [revealed_coin_option W allowed coin proposal N j ((mem_range.1 hj).trans_le hi)]
  cases coin j <;> simp

lemma revealed_proposal_option {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (N i : ℕ)
    (hi : i<(revealHistory W allowed coin proposal N).proposals.length) :
    (revealHistory W allowed coin proposal N).proposals[i]?=some (proposal i) := by
  rw [List.getElem?_eq_getElem hi,revealed_proposal_values]

open Classical in
theorem actual_history_action {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (x y : A → ℕ) (N i : ℕ) (hi : i<N) :
    historyAction (revealHistory W allowed coin proposal N) x y i =
      if acceptedEvent W allowed coin proposal i then
        some (x (proposal (rawCoinCount coin i)),y (proposal (rawCoinCount coin i))) else none := by
  classical
  unfold historyAction
  rw [revealed_coin_option W allowed coin proposal N i hi,revealed_history_rawCount W allowed coin proposal N i hi.le]
  by_cases H : acceptedEvent W allowed coin proposal i
  · have hc : coin i=true := H.2.1
    have hm := (past_coin_retained_iff W allowed coin proposal N i hi hc).2 H
    have hlen : rawCoinCount coin i<(revealHistory W allowed coin proposal N).proposals.length :=
      mem_range.1 ((revealed_retention W allowed coin proposal N).1 hm)
    simp [H,hc,hm,revealed_proposal_option W allowed coin proposal N _ hlen]
  · by_cases hc : coin i=true
    · have hm : rawCoinCount coin i∉(revealHistory W allowed coin proposal N).retained :=
        fun hm => H ((past_coin_retained_iff W allowed coin proposal N i hi hc).1 hm)
      simp [H,hc,hm]
    · simp [H,hc]

/-- An action on any earlier gate is frozen by its actual history,
regardless of the later trials and the later quota filling. -/
theorem actual_history_action_stable {A : Type} (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (x y : A → ℕ) (N N' i : ℕ)
    (hi : i<N) (hi' : i<N') : historyAction (revealHistory W allowed coin proposal N) x y i =
      historyAction (revealHistory W allowed coin proposal N') x y i := by
  rw [actual_history_action W allowed coin proposal x y N i hi,actual_history_action W allowed coin proposal x y N' i hi']
end
end MultiplicationBudget.RollingFourier
