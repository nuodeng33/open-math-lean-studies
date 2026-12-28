module

public import LogRank.CornerSquare

/-! A directed packing lemma. Only the outgoing counts are
bounded pointwise. Greedy removal also controls incoming ties. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

def around (S : Finset I) (R : I → I → Prop) (x : I) := S.filter (R x)

theorem incoming (R : I → I → Prop) (S : Finset I) (hn : S.Nonempty)
    (h : ∀ i ∈ S, (around S R i).card < m) :
    ∃ i ∈ S, (around S (Function.swap R) i).card < m := by
  have he : ∑ i ∈ S, (around S R i).card = ∑ i ∈ S, (around S (Function.swap R) i).card := by
    simp only [around,card_filter,Function.swap]
    rw [sum_comm]
  by_contra! hh
  exact (sum_lt_sum_of_nonempty hn (fun i hi => (h i hi).trans_le (hh i hi))).ne he

theorem select_both (R : I → I → Prop) (k : ℕ) (S : Finset I)
    (h : ∀ i ∈ S, (around S R i).card < m) (hn : k*(2*m) < S.card) :
    ∃ U ⊆ S, k < U.card ∧ ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ¬R i j := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hn)
    exact ⟨{i},singleton_subset_iff.mpr hi,by simp⟩
  | succ k ih =>
    obtain ⟨i,hi,hin⟩ := incoming R S (card_pos.mp (Nat.zero_le _ |>.trans_lt hn)) h
    let B := insert i (around S R i ∪ around S (Function.swap R) i)
    have hb : B.card ≤ 2*m := by
      apply ((card_insert_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) 1)).trans
      have := h i hi
      omega
    let V := S \ B
    have hv : k*(2*m) < V.card := by
      have hs : S.card - B.card ≤ V.card := le_card_sdiff _ _
      rw [Nat.succ_mul] at hn
      omega
    have hs : V ⊆ S := sdiff_subset
    have hh (j) (hj : j ∈ V) : (around V R j).card < m :=
      (card_le_card (filter_subset_filter _ hs)).trans_lt (h j (hs hj))
    obtain ⟨U,hU,hl,he⟩ := ih V hh hv
    have ht (j) (hj : j ∈ U) := (mem_sdiff.mp (hU hj)).2
    have hi' : i ∉ U := fun hh => ht i hh (mem_insert_self _ _)
    refine ⟨insert i U,insert_subset hi (hU.trans hs),by rw [card_insert_of_notMem hi']; omega,?_⟩
    intro j hj₀ l hL₀ hne
    rcases mem_insert.mp hj₀ with rfl|hj <;> rcases mem_insert.mp hL₀ with rfl|hL
    · exact (hne rfl).elim
    · exact fun hr => ht l hL (mem_insert_of_mem (mem_union_left _
        (mem_filter.mpr ⟨hs (hU hL),hr⟩)))
    · exact fun hr => ht j hj (mem_insert_of_mem (mem_union_right _
        (mem_filter.mpr ⟨hs (hU hj),hr⟩)))
    · exact he j hj l hL hne

end LogRank.Corners
