module

public import LogRank.TallyFamily

/-! Only new speaker labels are exposed. The other basis comes from the previous corner at no additional cost. -/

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

theorem child_frame (p : Frame f R C I J) (hk : K ⊆ R)
    (he : dim f K C = K.card) :
    ∃ J' ⊆ J, Frame f (hull f R C K) C K J' := by
  obtain ⟨J',hj,hu,hr⟩ := choose_columns f K J
  rw [← p.project hk,he] at hu
  have hh := in_hull (f := f) (C := C) hk
  exact ⟨J',hj,hh,hj.trans p.cols,hu.symm,hr.trans hu,
    le_antisymm (hull_dim.trans_eq he) (he.ge.trans (mono f hh Subset.rfl))⟩

variable [Fintype Z] [Nonempty Z]

theorem child (ih : Task Z m h t) (p : Frame f R C I J) (hk : K ⊆ I)
    (hw : W.Nonempty) (hs : Frozen W S)
    (hu : Valid f D E R C K J L M W (t+1)) :
    K.card ≤ 2^t ∧ Shared f L M W S (t+2) (t+1+bill h t K.card) (reads t K.card) := by
  let Q (H : Finset X) (w : Fin m → Z) :=
    Disjoint K H ∧ (K ∪ H) ⊆ L w ∧ dim f (K ∪ H) C = (K ∪ H).card ∧
      L w ⊆ hull f R C (K ∪ H)
  obtain ⟨H,U,T,q,hq⟩ := pin (t := t) D hw hs Q (by
    intro w j
    have hl := (hu w j).1
    obtain ⟨H,hH,hd,he,hh⟩ := extend f hl.hi hl.lo (p.ind hk)
    have ha := union_subset hl.lo hH
    have ht := capacity (patch_in (hu w j).2.2 ha (hu w j).2.1.lo)
    rw [← p.project (ha.trans hl.hi),he] at ht
    exact ⟨H,hH.trans hl.lab,(card_le_card subset_union_right).trans ht,hd,ha,he,hh⟩)
  obtain ⟨x,hx⟩ := q.alive
  obtain ⟨hd,hl,he,_⟩ := hq x hx
  obtain ⟨ha,hb,hp⟩ := hu x (q.sub hx)
  obtain ⟨J',hj,p'⟩ := child_frame p (hl.trans ha.hi) he
  have hr := capacity (patch_in hp hl (hj.trans hb.lo))
  rw [p'.core,card_union_of_disjoint hd] at hr
  have hv : Valid f D E (hull f R C (K ∪ H)) C (K ∪ H) J' L M U (t+1) := by
    intro w j
    obtain ⟨ha,hb,hh⟩ := hu w (q.sub j)
    obtain ⟨_,hl,_,he⟩ := hq w j
    exact ⟨⟨hl,he,ha.lab⟩,⟨hj.trans hb.lo,hb.hi,hb.lab⟩,hh⟩
  have ht := (ih p' q.alive q.fixed hv).pre q
  obtain ⟨h₁,h₂⟩ := replenish (h := h) hr
  rw [card_union_of_disjoint hd,h₁,h₂] at ht
  exact ⟨by omega,ht⟩

end LogRank.Tally
