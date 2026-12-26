module
public import RollingFourier.Quota

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

/-- Alongside trial counters retain the actual indices read from the
pre-supplied independent proposal list. A rejected trial advances
the prefix but contributes no retained index. -/
structure TrialRetention where
  counters : TrialCounters
  retained : Finset ℕ

def TrialRetention.zero : TrialRetention := ⟨TrialCounters.zero,∅⟩

def TrialRetention.step (W : ℕ) (coin allowed : Bool) (s : TrialRetention) : TrialRetention :=
  ⟨s.counters.step W coin allowed,
    if s.counters.accepted < W ∧ coin = true ∧ allowed = true then
      insert s.counters.tried s.retained else s.retained⟩

def retentionRun (W : ℕ) (coin : ℕ → Bool)
    (allowed : ℕ → TrialCounters → Bool) : ℕ → TrialRetention
  | 0 => TrialRetention.zero
  | n+1 => let s := retentionRun W coin allowed n
    s.step W (coin n) (allowed n s.counters)

lemma retention_counters (W : ℕ) (coin : ℕ → Bool)
    (allowed : ℕ → TrialCounters → Bool) (n : ℕ) :
    (retentionRun W coin allowed n).counters = trialRun W coin allowed n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [retentionRun,TrialRetention.step,trialRun,ih]

/-- Accepted positions are a sublist of the actual trial proposal
prefix, and their size is exactly the accepted quota count. No
independence assumption is imposed on this retained index set. -/
theorem retention_invariant (W : ℕ) (coin : ℕ → Bool)
    (allowed : ℕ → TrialCounters → Bool) (n : ℕ) :
    let s := retentionRun W coin allowed n
    s.retained ⊆ range s.counters.tried ∧ s.retained.card = s.counters.accepted := by
  induction n with
  | zero => simp [retentionRun,TrialRetention.zero,TrialCounters.zero]
  | succ n ih =>
    let s := retentionRun W coin allowed n
    have hsub : s.retained ⊆ range s.counters.tried := ih.1
    have hcard : s.retained.card = s.counters.accepted := ih.2
    have hfresh : s.counters.tried ∉ s.retained := fun h => (lt_irrefl _) (mem_range.1 (hsub h))
    have hstep : ∀ c p : Bool, let t := s.step W c p
      t.retained ⊆ range t.counters.tried ∧ t.retained.card = t.counters.accepted := by
      intro c p
      change _ ∧ _
      by_cases h : s.counters.accepted < W
      · cases c <;> cases p <;> simp [TrialRetention.step,TrialCounters.step,h,hcard,hfresh]
        all_goals try exact hsub
        · exact hsub.trans (range_subset_range.2 (Nat.le_succ _))
        · exact insert_subset_iff.2 ⟨mem_range.2 (Nat.lt_succ_self _),hsub.trans (range_subset_range.2 (Nat.le_succ _))⟩
      · simp [TrialRetention.step,TrialCounters.step,h,hcard,hsub]
    exact hstep _ _

/-- After a filled quota, the retained finite index type is a subset
of Fin(T) with exactly W entries, and T=W+Z. This is the actual
retained-list interface consumed by retained_integral and OneStep. -/
theorem retained_prefix_interface (W : ℕ) (coin : ℕ → Bool)
    (allowed : ℕ → TrialCounters → Bool) (n : ℕ)
    (hfilled : (retentionRun W coin allowed n).counters.accepted = W) :
    let s := retentionRun W coin allowed n
    ∃ S : Finset (Fin s.counters.tried), S.card = W ∧
      s.counters.tried = W+s.counters.rejected ∧
      S.image Fin.val = s.retained := by
  let s := retentionRun W coin allowed n
  have hi := retention_invariant W coin allowed n
  let S := s.retained.attach.image (fun i : s.retained =>
    (⟨i.val,mem_range.1 (hi.1 i.property)⟩ : Fin s.counters.tried))
  refine ⟨S,?_,?_,?_⟩
  · unfold S
    rw [card_image_of_injective _ (fun a b h => Subtype.val_injective (congrArg Fin.val h)),card_attach]
    exact hi.2.trans hfilled
  · have H := trialRun_invariant W coin allowed n
    rw [← retention_counters] at H
    exact by simpa [s,hfilled] using H
  · ext i
    simp only [S,mem_image,mem_attach]
    constructor
    · rintro ⟨j,⟨k,_,hk⟩,rfl⟩
      exact congrArg Fin.val hk ▸ k.property
    · intro hi'
      exact ⟨⟨i,mem_range.1 (hi.1 hi')⟩,⟨⟨i,hi'⟩,trivial,rfl⟩,rfl⟩

end
end MultiplicationBudget.RollingFourier
