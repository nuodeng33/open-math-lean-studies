module

public import LogRank.MailBookAdaptive
public import LogRank.TileReply

/-! Both directions use the same rank budgets. The mirror table keeps a
short ordinary protocol while both prescribed reply menus incur exactly half error. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mail

open Finset StructureCompetition LogRankConjecture
open scoped Classical
variable {X Y : Type} {a b j n r : ℕ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

/-- The asymmetric rank bound allows the choice of either first speaker. -/
theorem book_split (hr : (commMatrix f).rank ≤ r)
    (hb : height a ≤ b) (hab : r * height a ≤ a*b) :
    W (answers Y (2^95*b)) (rows f) (2^(2*a+height r)) = 0 ∧
    W (answers X (2^95*b)) (rows (Function.swap f)) (2^(2*a+height r)) = 0 := by
  have ht : (commMatrix (Function.swap f)).rank ≤ r := by
    change (commMatrix f).transpose.rank ≤ _
    rwa [Matrix.rank_transpose]
  exact ⟨(Tile.split hr hb hab).book_zero,(Tile.split ht hb hab).book_zero⟩

theorem book_both (hr : (commMatrix f).rank ≤ r) :
    W (answers Y (2^101*budget r)) (rows f) (2^(3*budget r)) = 0 ∧
    W (answers X (2^101*budget r)) (rows (Function.swap f)) (2^(3*budget r)) = 0 ∧
    Computes f (2^102*budget r) := by
  obtain ⟨h₁,h₂,h₃⟩ := Tile.both hr
  exact ⟨h₁.book_zero,h₂.book_zero,h₃⟩

omit [Nonempty Y] in
theorem book_below (h : ¬ Reply f a b) (hj : 1 ≤ j) (ha : j ≤ 2^a) :
    W (answers Y b) (rows f) j = 1/2 := by
  apply le_antisymm (book_half f b hj)
  rw [← (book_gap h).1]
  exact W_antitone _ (rows_compact f) (rows_nonempty f) hj ha

open Contexts.Probes

theorem book_mirror (n : ℕ) [NeZero n] :
    (commMatrix (mirror n)).rank ≤ 8*n^2+3 ∧
    Computes (mirror n) (bits n (2*n)) ∧
    ∀ a b : ℕ, a < n → b < n →
      let S := answers (Point n (2*n)) b
      let K := rows (mirror n)
      let K' := rows (Function.swap (mirror n))
      (∀ j : ℕ, 1 ≤ j → j ≤ 2^a → W S K j = 1/2 ∧ W S K' j = 1/2) ∧
      Gamma S K = (if b = 0 then 0 else 1/2) ∧
      Gamma S K' = (if b = 0 then 0 else 1/2) ∧
      (1 ≤ b → W_inf S K = 0 ∧ W_inf S K' = 0) := by
  obtain ⟨hr,hd,h⟩ := mirror_lower n
  refine ⟨hr,hd,?_⟩
  intro a b ha hb S K K'
  have h₁ : ¬ Reply (mirror n) a b :=
    fun he => (h a b (Or.inl he)).elim ha.not_ge hb.not_ge
  have h₂ : ¬ Reply (Function.swap (mirror n)) a b :=
    fun he => (h a b (Or.inr he)).elim ha.not_ge hb.not_ge
  exact ⟨fun _ hj hu => ⟨book_below h₁ hj hu,book_below h₂ hj hu⟩,
    (book_gap h₁).2.2,(book_gap h₂).2.2,fun ht => ⟨book_inf _ ht,book_inf _ ht⟩⟩

/-- At the half threshold the constant decoder works on every row.
Below it no real decoder improves the two Boolean protocols. -/
theorem book_mirror_half [NeZero n] (ha : a < n) (hb : b < n) (h₀ : 1 ≤ b) :
    let S := answers (Point n (2*n)) b
    let K := rows (mirror n)
    let K' := rows (Function.swap (mirror n))
    W S K (2^a) = 1/2 ∧ W S K' (2^a) = 1/2 ∧
    Gamma S K = 1/2 ∧ Gamma S K' = 1/2 ∧ W_inf S K = 0 ∧ W_inf S K' = 0 := by
  obtain ⟨hw,h₁,h₂,ht⟩ := (book_mirror n).2.2 a b ha hb
  have hx := hw (2^a) (Nat.one_le_pow _ _ (by decide)) le_rfl
  rw [ite_eq_right (by omega : b ≠ 0)] at h₁ h₂
  exact ⟨hx.1,hx.2,h₁,h₂,ht h₀⟩

end LogRank.Mail
