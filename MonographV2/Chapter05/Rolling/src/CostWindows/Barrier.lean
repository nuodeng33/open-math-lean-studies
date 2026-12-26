module

public import CostWindows.Split

@[expose] public section
namespace MultiplicationBudget.CostWindows
open ReverseBounds StableProfiles CostFlatness CostTransport Finset MeasureTheory Filter
noncomputable section

def exceptions (P : Sample) (i m : ℕ) :=
  (P.pre i).filter fun j => m < (P.g j).z

/-- At a chronological cut the previous selected pivots above m
are rare, and every later actual old set contains enough pivots
at or above m. -/
structure Barrier (P : Sample) (i m d : ℕ) : Prop where
  pos : 0 < m
  few : (exceptions P i m).card < d
  many : ∀ j ∈ P.s, i ≤ j →
    d ≤ ((P.old j).filter fun z => m ≤ z).card ∧ P.c j < d

variable {P : Sample} {m i j d : ℕ}

theorem barrier_of_rank (P : Sample) (i m d : ℕ) (D : Finset ℕ)
    (pos : 0 < m) (few : (highRows D m).card < d)
    (many : d ≤ (D.filter fun z => m ≤ z).card)
    (previous : ∀ j ∈ P.s, j < i → (P.g j).z ∈ D)
    (later : ∀ j ∈ P.s, i ≤ j → D ⊆ P.old j ∧ P.c j < d) :
    Barrier P i m d := by
  refine ⟨pos,?_,?_⟩
  · let s := exceptions P i m
    let r := fun j => (P.g j).z
    have sub : s.image r ⊆ highRows D m := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨left,above⟩ := mem_filter.mp hj
      obtain ⟨inside,before⟩ := P.before.mp left
      exact mem_filter.mpr ⟨previous _ inside before,above⟩
    have inj : Set.InjOn r ↑s := P.separate.mono
      (show s ⊆ P.s from (filter_subset ..).trans (P.pre_sub i))
    exact (card_image_of_injOn inj).symm.trans_lt ((card_le_card sub).trans_lt few)
  intro j hj le
  obtain ⟨sub,cheap⟩ := later _ hj le
  exact ⟨many.trans (card_le_card (filter_subset_filter _ sub)),cheap⟩

lemma later_threshold (h : Barrier P i m d) (hj : j ∈ P.s) (le : i ≤ j) :
    m ≤ (P.g j).a ∧ m ≤ (P.g j).z-(P.g j).a := by
  obtain ⟨many,cheap⟩ := h.many j hj le
  have budget := Nat.cast_lt (α := ℝ) |>.mp ((P.paid j hj).trans_lt cheap)
  have bound (n : ℕ) (small : (highRows (P.old j) n).card < d) : m ≤ n := by
    by_contra! bad
    have sub : (P.old j).filter (fun z => m ≤ z) ⊆ highRows (P.old j) n :=
      fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,bad.trans_le (mem_filter.mp hz).2⟩
    exact small.not_ge (many.trans (card_le_card sub))
  refine ⟨bound _ ?_,bound _ ((LocalFlags.threshold_cost ..).trans_lt budget)⟩
  unfold cost at budget
  omega

lemma Barrier.later (h : Barrier P i m d) (hj : j ∈ P.s) (le : i ≤ j)
    {t : ℝ} (ne : (P.g j).ρ t ≠ 0) : level m < t := by
  have low := later_threshold h hj le
  have fit : m ≤ LocalFlags.threshold (P.g j).a (P.g j).a (P.g j).z := le_min low.1 low.2
  have cap := LocalFlags.profile_start h.pos fit le_rfl
  exact lt_of_not_ge fun ht => ne (strip_early (P.g j).range.2 (ht.trans cap))

lemma earlier (hj : j ∈ P.s) (lt : j < i)
    (ok : j ∉ exceptions P i m) {t : ℝ} (ne : (P.g j).ρ t ≠ 0) : t ≤ level m := by
  have small : (P.g j).z ≤ m := le_of_not_gt fun bad =>
    ok (mem_filter.mpr ⟨P.before.mpr ⟨hj,lt⟩,bad⟩)
  exact (le_of_not_gt fun late => ne ((P.g j).density.late late)).trans
    (level_le (P.g j).pos small)

end
end MultiplicationBudget.CostWindows
