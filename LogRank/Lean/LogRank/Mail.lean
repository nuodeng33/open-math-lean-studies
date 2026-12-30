module

public import LogRank.MailCore
public import LogRank.Extraction

/-! A cover by sets with few column patterns gives a two-message protocol.
Repeated rows use the same representative throughout the cover. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.Mail

open Finset LogRankConjecture
variable {X Y : Type} {r a b : ℕ} {f : X → Y → Bool}

/-- An input may be represented by a row in a covering block.
The second message records the exact restriction to that block. -/
theorem of_blocks [Fintype Y] {I : Type} [Fintype I]
    (ha : Fintype.card I ≤ 2^a) (block : I → Finset X)
    (hp : ∀ i, Nat.card (Set.range (fun y : Y => fun x : ↥(block i) => f x y)) ≤ 2^b)
    (h : ∀ x, ∃ i, ∃ u ∈ block i, f u = f x) : Reply f a b := by
  classical
  choose first row hrow he using h
  let pattern (i : I) (y : Y) (x : ↥(block i)) := f x y
  let code (i : I) : Set.range (pattern i) ↪ Fin (2^b) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
      exact hp i))
  let read (x : X) (c : Set.range (pattern (first x))) :=
    c.val ⟨row x,hrow x⟩
  refine Reply.of_labels ha (Fintype.card_fin (2^b)).le first
    (fun i y => code i (Set.rangeFactorization (pattern i) y))
    (fun x => Function.extend (code (first x)) (read x) (fun _ => false))
    (fun x y => ?_)
  rw [(code (first x)).injective.extend_apply]
  exact congrFun (he x) y

/-- A block occupying a fraction at least 2^(-a) of each remaining set
can be chosen in at most 2^a times (r+1) steps on distinct rows. -/
theorem of_local_sharp [Fintype X] [Fintype Y] (hr : (commMatrix f).rank ≤ r)
    (h : ∀ S : Finset X, S.Nonempty → ∃ T : Finset X, T ⊆ S ∧ T.Nonempty ∧
      S.card ≤ 2^a * T.card ∧
      Nat.card (Set.range (fun y : Y => fun i : ↥T => f i y)) ≤ 2^b) :
    Reply f (a + height r) b := by
  classical
  let P (T : Finset X) :=
    Nat.card (Set.range (fun y : Y => fun i : ↥T => f i y)) ≤ 2^b
  have hx : Extracts P (2^a) := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hs
    · refine ⟨∅,Subset.rfl,by simp,?_⟩
      unfold P
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_le_one_iff.mpr (fun _ _ => Subsingleton.elim _ _)).trans
        (Nat.one_le_pow _ _ (by decide))
    obtain ⟨T,ht,_,hs',hp⟩ := h S hs
    exact ⟨T,ht,hs',hp⟩
  let R := univ.image (representative f)
  have hR : R.card < 2^(r+1) := by
    have ht : (bitMatrix f).rank ≤ r := by rwa [matrix_eq] at hr
    apply (card_image_le.trans (card_univ.trans_le (row_card f))).trans_lt
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le ht)
  obtain ⟨F,hF,hp,hc⟩ := hx.library (by positivity) hR
  have hu : Fintype.card (↥F) ≤ 2^(a+height r) := by
    rw [Fintype.card_coe,pow_add]
    exact hF.trans (Nat.mul_le_mul_left _ (lt_two_height r))
  refine of_blocks hu Subtype.val (fun t => hp t t.property) (fun x => ?_)
  let u := Set.rangeFactorization f x
  obtain ⟨T,hT,ht⟩ := hc (representative f u) (mem_image_of_mem _ (mem_univ u))
  exact ⟨⟨T,hT⟩,representative f u,ht,representative_apply f u⟩

theorem of_local [Fintype X] [Fintype Y] (hr : (commMatrix f).rank ≤ r)
    (h : ∀ S : Finset X, S.Nonempty → ∃ T : Finset X, T ⊆ S ∧ T.Nonempty ∧
      S.card ≤ 2^a * T.card ∧
      Nat.card (Set.range (fun y : Y => fun i : ↥T => f i y)) ≤ 2^b) :
    Reply f (a + height r + 1) b :=
  (of_local_sharp hr h).mono (Nat.le_succ _) le_rfl

end LogRank.Mail
