module

public import LogRank.TallyRoute

/-! Induct on the protocol budget. Each split keeps a common patch after two sequential, compatible restrictions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {R I K : Finset X} {C J : Finset Y}
    {D : Deck Z X m h} {E : Deck Z Y m h}
    {L A B : (Fin m → Z) → Finset X} {M : (Fin m → Z) → Finset Y}
    {W V : Words Z m} {S T : Finset (Fin m)} {a e : ℕ}

variable [Fintype Z] [Nonempty Z]

theorem row (ih : Task Z m h t) (p : Frame f R C I J)
    (hw : W.Nonempty) (hs : Frozen W S)
    (hu : Routed f D E R C I J L M W (t+1)) :
    Shared f L M W S (t+1+2) (bill h (t+1) I.card - 1) (reads (t+1) I.card) := by
  obtain ⟨K,hk,V,A,B,q,he,hA,hB⟩ := route hw hs hu
  obtain ⟨hl,U,P,R₁,C₁,u,hp,h₁⟩ := child ih p hk q.alive q.fixed hA
  have hv : Valid f D E R C (I \ K) J B M U (t+1) := fun w j => hB w (u.sub j)
  obtain ⟨hr,F,Q,R₂,C₂,v,ht,h₂⟩ := child ih p sdiff_subset u.alive u.fixed hv
  have hd : K.card + (I \ K).card = I.card := by
    rw [card_sdiff_of_subset hk]
    have := card_le_card hk
    omega
  have hf := branch_bill (h := h) hl hr
  have hg := branch_reads hl hr
  rw [hd] at hf hg
  refine ⟨F,Q,R₁ ∪ R₂,C₁ ∩ C₂,((q.trans u).trans v).weaken (by omega) (by omega),
    join hp ht,fun w j => ?_⟩
  obtain ⟨ha,ha'⟩ := h₁ w (v.sub j)
  obtain ⟨hb,hb'⟩ := h₂ w j
  rw [← he w (u.sub (v.sub j))]
  exact ⟨union_subset_union ha hb,subset_inter ha' hb'⟩

theorem step (ih : Task Z m h t) : Task Z m h (t+1) := by
  intro X Y f D E R C I J L M W S p hw hs hu
  let G (a : Bool) (w : Fin m → Z) := if a then
      Divide f (L w) (M w) (t+1)
    else Divide (Function.swap f) (M w) (L w) (t+1)
  obtain ⟨a,V,v,he⟩ := bucket hw hs (b := 1) (A := Bool) (by decide) G (by
    intro w j
    rcases split (hu w j).2.2 with hc | hc
    · exact ⟨true,hc⟩
    exact ⟨false,hc⟩)
  have hb : 0 < bill h (t+1) I.card := by unfold bill; positivity
  cases a with
  | true =>
    have hh : Routed f D E R C I J L M V (t+1) := fun w j =>
      ⟨(hu w (v.sub j)).1,(hu w (v.sub j)).2.1,he w j⟩
    exact ((row ih p v.alive v.fixed hh).pre v).weaken (by omega) (by omega)
  | false =>
    have hh : Routed (Function.swap f) E D C R J I M L V (t+1) := fun w j =>
      ⟨(hu w (v.sub j)).2.1,(hu w (v.sub j)).1,he w j⟩
    have hz := (row ih p.swap v.alive v.fixed hh).swap.pre v
    rw [← p.eq] at hz
    exact hz.weaken (by omega) (by omega)

/-- A common patch for an adaptively selected family of ordered lists.
The read bound charges no inherited basis position twice. -/
theorem tree (Z : Type) [Fintype Z] [Nonempty Z] (m h t : ℕ) : Task Z m h t := by
  induction t with
  | zero => exact start Z m h
  | succ t ih => exact step ih

end LogRank.Tally
