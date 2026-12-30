module

public import LogRank.SpanListFamily

/-! Choose one genuine row basis avoiding a rare set of ordered
tuples simultaneously on all injections. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SpanList

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}


variable [Fintype X] [Fintype Y]

theorem block (hc : Stable f d a) (ha : 0 < a) (hr : 2 ≤ (bitMatrix f).rank)
    (hk : k ≤ (bitMatrix f).rank) (B : Finset (Fin k → X))
    (hb : B.card * (bitMatrix f).rank ^ (2*k) < Fintype.card X^k) :
    ∃ l : Fin (bitMatrix f).rank ↪ X,
      (bitMatrix f).rank ≤ rrank (bitMatrix f) (seen l) ∧
      ∀ e : Fin k ↪ Fin (bitMatrix f).rank, l ∘ e ∉ B := by
  let _ := hc.left
  let r := (bitMatrix f).rank
  obtain ⟨L,hL,h⟩ := family hc ha hr le_rfl
  have hh : r^k*B.card < breadth f^k := by
    apply Nat.lt_of_mul_lt_mul_left (a := r^k)
    have hh := hb.trans_le (Nat.pow_le_pow_left (enough (f:=f) (by omega)) k)
    rw [mul_pow,two_mul,pow_add] at hh
    apply lt_of_eq_of_lt _ hh
    unfold r
    ring
  obtain ⟨p,hp⟩ := avoid L hL B (by unfold breadth;exact Nat.succ_pos _) hk hh
  have hin : Function.Injective (L p) := by
    have he : (univ.image (L p)).card = (univ : Finset (Fin r)).card := by
      rw [card_univ,Fintype.card_fin]
      exact (seen_len _).antisymm ((h p).trans (rrank_card ..))
    exact fun _ _ h' => (card_image_iff.mp he) (mem_univ _) (mem_univ _) h'
  exact ⟨⟨L p,hin⟩,h p,hp⟩

omit [Fintype X] in
theorem full {l : Fin r ↪ X} (h : r ≤ rrank (bitMatrix f) (seen l)) :
    LinearIndependent ℝ ((bitMatrix f).row ∘ l) := by
  have he : spanRows (bitMatrix f) (seen l) =
      Submodule.span ℝ (Set.range ((bitMatrix f).row ∘ l)) := by
    unfold spanRows
    congr 1
    ext u
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨i,_,hi⟩ := mem_image.mp x.property
      exact ⟨i,congrArg (bitMatrix f).row hi⟩
    rintro ⟨i,rfl⟩
    exact ⟨⟨_,mem_image_of_mem l (mem_univ i)⟩,rfl⟩
  rw [← spanRows_dim,he] at h
  exact linearIndependent_iff_card_eq_finrank_span.mpr
    (le_antisymm (by rw [Fintype.card_fin,Set.finrank];exact h) (finrank_range_le_card ..))

end LogRank.SpanList
