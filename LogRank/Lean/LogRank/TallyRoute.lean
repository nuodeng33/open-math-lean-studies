module

public import LogRank.TallyChild

/-! Route a fixed parent basis to its two children by a single subset of that basis. -/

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

def Routed (f : X → Y → Bool) (D : Deck Z X m h) (E : Deck Z Y m h)
    (R : Finset X) (C : Finset Y) (I : Finset X) (J : Finset Y)
    (L : (Fin m → Z) → Finset X) (M : (Fin m → Z) → Finset Y)
    (W : Words Z m) (c : ℕ) :=
  ∀ w ∈ W, Fits D R I (L w) w ∧ Fits E C J (M w) w ∧
    Divide f (L w) (M w) c

variable [Fintype Z]

theorem route (hw : W.Nonempty) (hs : Frozen W S)
    (hu : Routed f D E R C I J L M W c) :
    ∃ K ⊆ I, ∃ V A B, Trace W V S S I.card 0 ∧
      (∀ w ∈ V, A w ∪ B w = L w) ∧
      Valid f D E R C K J A M V c ∧ Valid f D E R C (I \ K) J B M V c := by
  have hh : ∀ w ∈ W, ∃ A B, A ∪ B = L w ∧
      Relay.Patch f A (M w) c ∧ Relay.Patch f B (M w) c := by
    intro w j
    obtain ⟨A,B,_,he,hp⟩ := (hu _ j).2.2
    exact ⟨A,B,he,hp⟩
  choose! A B hAB using hh
  let P (K : I.powerset) (w : Fin m → Z) := I ∩ A w = K.val
  have hc : Fintype.card ↥I.powerset ≤ 2^I.card := by
    rw [Fintype.card_coe,card_powerset]
  obtain ⟨K,V,q,hq⟩ := bucket hw hs hc P (fun w _ =>
    ⟨⟨I ∩ A w,mem_powerset.mpr inter_subset_left⟩,rfl⟩)
  refine ⟨K,mem_powerset.mp K.property,V,A,B,q,fun w i => (hAB _ (q.sub i)).1,?_,?_⟩
  · intro w j
    obtain ⟨hl,hm,_⟩ := hu w (q.sub j)
    obtain ⟨he,hp,_⟩ := hAB w (q.sub j)
    have ha : A w ⊆ L w := he ▸ subset_union_left
    have hk : K.val ⊆ A w := by rw [← show I ∩ A w = K.val from hq w j]; exact inter_subset_right
    exact ⟨⟨hk,ha.trans hl.hi,ha.trans hl.lab⟩,hm,hp⟩
  · intro w j
    obtain ⟨hl,hm,_⟩ := hu w (q.sub j)
    obtain ⟨he,_,hp⟩ := hAB w (q.sub j)
    have hb : B w ⊆ L w := he ▸ subset_union_right
    have hk : I \ K.val ⊆ B w := by
      intro x hx
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hx
      have hx' := hl.lo hi
      rw [← he] at hx'
      rw [← show I ∩ A w = K.val from hq w j] at hn
      exact (mem_union.mp hx').resolve_left fun i => hn (mem_inter.mpr ⟨hi,i⟩)
    exact ⟨⟨hk,hb.trans hl.hi,hb.trans hl.lab⟩,hm,hp⟩

end LogRank.Tally
