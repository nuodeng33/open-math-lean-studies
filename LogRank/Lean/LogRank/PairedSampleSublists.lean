module

public import LogRank.PairedSampleSource

/-! A single matching of original inputs controls every large submatching simultaneously. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairedSample

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool} {c : Bool}

/-- Without any changes of answers one can test all lengths with
2^n at least 16r, using a smaller cover threshold. -/
theorem sublists (hr : (commMatrix f).rank ≤ r)
    (hc : ¬ Covers f c (2^Nested.price a * (2*r+1))) :
    ∃ (l : Fin (2^a) ↪ X) (e : Fin (2^a) ↪ Y),
      (∀ j, f (l j) (e j) = c) ∧
      ∀ {n m : ℕ}, Size a r n m → ∀ i : Fin m ↪ Fin (2^a),
        detCommComplexity (fun x y => f (l (i x)) (e (i y))) = n+1 := by
  have h : ExistsPairs f c a := pairs_of_large (fun h =>
    hc (h.mono (Nat.mul_le_mul_left _ (by omega))))
  obtain ⟨Z,inst,hn,l,e,hp⟩ := h
  obtain ⟨w,hl,he,hu⟩ := lists hr hp
  refine ⟨⟨_,hl⟩,⟨_,he⟩,fun i => hp.diag (w i),?_⟩
  intro n m q i
  refine le_antisymm ((computes_row_count _ ((Fintype.card_range_le _).trans
    ((Fintype.card_fin _).le.trans q.sample))).cost_le) (Nat.succ_le_of_lt (lt_of_not_ge ?_))
  exact fun hh => hu ⟨n,m,q,i,(computes_iff _).mpr hh⟩

end LogRank.PairedSample
