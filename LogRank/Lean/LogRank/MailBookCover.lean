module

public import LogRank.MailBookRows

/-! Finite closed-neighborhood covers of the actual rows give Boolean
protocols with precisely the same number of first messages. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mail

open Finset StructureCompetition LogRankConjecture
open scoped Classical
variable {X Y : Type} {a b j n r : ℕ} {f : X → Y → Bool}

/-- An arbitrary first alphabet of cardinality j and a b-bit reply. -/
def Encodes (f : X → Y → Bool) (j b : ℕ) : Prop :=
  ∃ (first : X → Fin j) (second : Fin j → Encoder Y b) (answer : X → Fin (2^b) → Bool),
    ∀ x y, answer x (second (first x) y) = f x y

theorem encodes_iff : Encodes f (2^a) b ↔ Reply f a b := by
  constructor
  · rintro ⟨u,v,d,h⟩
    exact ⟨u,v,d,h⟩
  rintro ⟨u,v,d,h⟩
  exact ⟨u,v,d,h⟩

variable [Fintype X] [Fintype Y] [Nonempty X]

theorem book_nonneg (f : X → Y → Bool) (b : ℕ) (hj : 1 ≤ j) :
    0 ≤ W (answers Y b) (rows f) j :=
  (W_inf_nonneg _ (rows_compact f) (rows_nonempty f)).trans
    (W_inf_le_W _ (rows_compact f) (rows_nonempty f) (answers_nonempty _ _) hj)

theorem book_half (f : X → Y → Bool) (b : ℕ) (hj : 1 ≤ j) :
    W (answers Y b) (rows f) j ≤ 1/2 := by
  apply (W_le_iff_closed_nbhd_cover _ (rows_compact f) (rows_nonempty f) hj _).mpr
  let e : Encoder Y b := fun _ => ⟨0,by positivity⟩
  refine ⟨{e},singleton_nonempty _,by simpa using hj,?_⟩
  rintro _ ⟨x,rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨e,mem_singleton_self _,answers_half _ _ _⟩

theorem book_round (hj : 1 ≤ j) (h : W (answers Y b) (rows f) j < 1/2) :
    Encodes f j b := by
  obtain ⟨T,_,hc,ht⟩ := (W_le_iff_closed_nbhd_cover _ (rows_compact f)
    (rows_nonempty f) hj (W (answers Y b) (rows f) j)).mp le_rfl
  have hx (x : X) : ∃ e : ↥T, ∃ d : Fin (2^b) → Bool, ∀ y, d (e.val y) = f x y := by
    obtain ⟨e,he,hh⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_range_self x))
    exact ⟨⟨e,he⟩,answers_round e x (lt_of_le_of_lt hh h)⟩
  choose u d hd using hx
  obtain ⟨l⟩ : Nonempty (↥T ↪ Fin j) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_coe,Fintype.card_fin])
  let e₀ : Encoder Y b := fun _ => ⟨0,by positivity⟩
  refine ⟨l ∘ u, Function.extend l Subtype.val (fun _ => e₀), d, fun x y => ?_⟩
  rw [Function.comp_apply,l.injective.extend_apply]
  exact hd x y

theorem Encodes.book_zero (h : Encodes f j b) (hj : 1 ≤ j) :
    W (answers Y b) (rows f) j = 0 := by
  obtain ⟨u,v,d,he⟩ := h
  apply le_antisymm _ (book_nonneg _ _ hj)
  apply (W_le_iff_closed_nbhd_cover _ (rows_compact f) (rows_nonempty f) hj _).mpr
  let _ : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
  refine ⟨univ.image v,univ_nonempty.image _,card_image_le.trans (by simp),?_⟩
  rintro _ ⟨x,rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨v (u x),mem_image_of_mem _ (mem_univ _),
    (answers_hit (f := f) _ x ⟨d x,he x⟩).le⟩

theorem Reply.book_zero (h : Reply f a b) :
    W (answers Y b) (rows f) (2^a) = 0 :=
  (encodes_iff.mpr h).book_zero (Nat.one_le_pow _ _ (by decide))

theorem book_value (f : X → Y → Bool) (b : ℕ) (hj : 1 ≤ j) :
    W (answers Y b) (rows f) j = if Encodes f j b then 0 else 1/2 := by
  split
  · exact Encodes.book_zero ‹_› hj
  next h => exact le_antisymm (book_half _ _ hj) (le_of_not_gt fun ht => h (book_round hj ht))

theorem book (f : X → Y → Bool) (a b : ℕ) :
    W (answers Y b) (rows f) (2^a) = if Reply f a b then 0 else 1/2 := by
  rw [book_value f b (Nat.one_le_pow _ _ (by decide)),encodes_iff]

theorem book_threshold (f : X → Y → Bool) (b : ℕ) (hj : 1 ≤ j) (t : ℝ) :
    W (answers Y b) (rows f) j ≤ t ↔ 1/2 ≤ t ∨ (0 ≤ t ∧ Encodes f j b) := by
  rw [book_value f b hj]
  split
  next h => exact ⟨fun ht => Or.inr ⟨ht,h⟩,
    fun hv => hv.elim (fun ht => (by norm_num : (0:ℝ) ≤ 1/2).trans ht) And.left⟩
  next h => simp [h]

end LogRank.Mail
