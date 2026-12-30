module

public import LogRank.TurnsFuse

/-! Disjoint labels for a cover preserving the whole row across every continuation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

open LogRankConjecture
variable [Fintype X] [Fintype Y] {P : Finset X → Prop}

theorem blocks (hr : (commMatrix f).rank ≤ r)
    (h : ∀ S : Finset X, S.Nonempty → ∃ T : Finset X, T ⊆ S ∧ T.Nonempty ∧
      S.card ≤ 2^a*T.card ∧ P T) :
    ∃ (I : Type) (_ : Fintype I) (u : I → Finset X) (p : X → I)
        (q : ∀ i, X → ↥(u i)),
      Fintype.card I ≤ 2^(a+height r) ∧
      (∀ i, (u i).Nonempty ∧ P (u i)) ∧
      ∀ x, f (q (p x) x).val = f x := by
  have he : Extracts (fun T => T.Nonempty → P T) (2^a) := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact ⟨∅,Subset.rfl,by simp,fun hn => absurd hn not_nonempty_empty⟩
    obtain ⟨T,ht,_,hc,hp⟩ := h S hs
    exact ⟨T,ht,hc,fun _ => hp⟩
  let R := univ.image (representative f)
  have hR : R.card < 2^(r+1) := by
    have ht : (bitMatrix f).rank ≤ r := by rwa [matrix_eq] at hr
    apply (card_image_le.trans (card_univ.trans_le (row_card f))).trans_lt
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le ht)
  obtain ⟨F,hF,hp,hc⟩ := he.library (by positivity) hR
  let A := F.filter Finset.Nonempty
  have hu : Fintype.card (↥A) ≤ 2^(a+height r) := by
    rw [Fintype.card_coe,pow_add]
    exact (card_filter_le _ _).trans (hF.trans (Nat.mul_le_mul_left _ (lt_two_height r)))
  let g (x : X) := representative f (Set.rangeFactorization f x)
  have cover (x : X) : ∃ i : ↥A, g x ∈ i.val := by
    obtain ⟨T,hT,ht⟩ := hc (g x) (mem_image_of_mem _ (mem_univ _))
    exact ⟨⟨T,mem_filter.mpr ⟨hT,⟨_,ht⟩⟩⟩,ht⟩
  choose p hq using cover
  have ha (i : ↥A) : i.val.Nonempty := (mem_filter.mp i.property).2
  let q (i : ↥A) (x : X) : ↥(i.val) :=
    if h : g x ∈ i.val then ⟨g x,h⟩ else ⟨(ha i).choose,(ha i).choose_spec⟩
  refine ⟨↥A,inferInstance,Subtype.val,p,q,hu,fun i =>
    ⟨ha i,hp _ (mem_filter.mp i.property).1 (ha i)⟩,?_⟩
  intro x
  simp only [q,dite_eq_left (hq x)]
  exact representative_apply _ _

end LogRank.Turns
