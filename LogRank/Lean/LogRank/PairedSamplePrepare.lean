module

public import LogRank.PairedSampleStart

/-! Choose the two bases in order on nested families and charge for both descriptions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairedSample

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}
variable [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Z]
  {f : X → Y → Bool} {l : Z → X} {e : Z → Y} {W : Words Z m}
  {D : Deck Z X m (t+1)} {E : Deck Z Y m (t+1)}
  {I : Finset X} {J : Finset Y} {S : Finset (Fin m)} {w : Fin m → Z}

theorem prepare (hr : (commMatrix f).rank ≤ r)
    (hW : Fintype.card Z^m ≤ 2^b*W.card)
    (hu : ∀ w ∈ W, Relay.Patch f (D.labels w) (E.labels w) (t+1)) :
    ∃ (I : Finset X) (J : Finset Y) (B : Finset X)
      (U : Words Z m) (T : Finset (Fin m)),
      I.card ≤ r ∧ B.card = J.card ∧ J.card ≤ I.card ∧ J.card ≤ 2^t ∧
      Trace univ U ∅ T (b+(t+1+1+(t+1)*I.card)+(t+1+1+(t+1)*J.card))
        (I.card+J.card) ∧
      Frame f (Tally.hull f univ univ I) (Tally.hull (Function.swap f) univ I J) B J ∧
      Valid f D E (Tally.hull f univ univ I) (Tally.hull (Function.swap f) univ I J)
        B J D.labels E.labels U (t+1) := by
  have v := Nested.start_trace hW
  let P (I : Finset X) (w : Fin m → Z) :=
    I ⊆ D.labels w ∧ I.card ≤ r ∧ D.labels w ⊆ Tally.hull f univ univ I
  obtain ⟨I,V,Q,u,hp⟩ := pin D v.alive v.fixed P (t := t+1) (by
    intro w _
    obtain ⟨I,hi,hk,hx⟩ := select_rows f (D.labels w)
    exact ⟨I,hi,(card_le_card hi).trans (D.short _),hi,hk.trans hr,hx⟩)
  let H (J : Finset Y) (w : Fin m → Z) :=
    J ⊆ E.labels w ∧ J.card ≤ I.card ∧ dim f I J = J.card ∧
      E.labels w ⊆ Tally.hull (Function.swap f) univ I J
  obtain ⟨J,U,T,q,hq⟩ := pin E u.alive u.fixed H (t := t+1) (by
    intro w _
    obtain ⟨J,hj,hk,hh⟩ := select_cols f I (E.labels w)
    exact ⟨J,hj,(card_le_card hj).trans (E.short _),hj,hk,hh⟩)
  obtain ⟨x,hx⟩ := q.alive
  obtain ⟨hi,hk,_⟩ := hp _ (q.sub hx)
  obtain ⟨hj,hl,he,_⟩ := hq _ hx
  obtain ⟨B,hb,p⟩ := fixed_frame he
  have hs := Tally.capacity (patch_in (hu _ (u.sub (q.sub hx))) hi hj)
  refine ⟨I,J,B,U,T,hk,p.eq,hl,he.ge.trans hs,
    by simpa only [zero_add] using (v.trans u).trans q,p,?_⟩
  intro w j
  obtain ⟨h₁,_,h₂⟩ := hp w (q.sub j)
  obtain ⟨h₃,_,_,h₄⟩ := hq w j
  exact ⟨⟨hb.trans h₁,h₂,Subset.rfl⟩,⟨h₃,h₄,Subset.rfl⟩,hu _ (u.sub (q.sub j))⟩

end LogRank.PairedSample
