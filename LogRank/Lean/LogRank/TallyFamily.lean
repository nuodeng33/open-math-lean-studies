module

public import LogRank.TallyHull
public import LogRank.TallyPatch
public import LogRank.TallyBill

/-! Induction invariant for the entire family of paired samples. -/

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

/-- Current sample, inherited basis, and the two ambient bounds. -/
structure Fits (D : Deck Z X m h) (R I H : Finset X) (w : Fin m → Z) : Prop where
  lo : I ⊆ H
  hi : H ⊆ R
  lab : H ⊆ D.labels w

def Valid (f : X → Y → Bool) (D : Deck Z X m h) (E : Deck Z Y m h)
    (R : Finset X) (C : Finset Y) (I : Finset X) (J : Finset Y)
    (L : (Fin m → Z) → Finset X) (M : (Fin m → Z) → Finset Y)
    (W : Words Z m) (c : ℕ) :=
  ∀ w ∈ W, Fits D R I (L w) w ∧ Fits E C J (M w) w ∧
    Relay.Patch f (L w) (M w) c

variable [Fintype Z]

/-- All paired samples in the retained family fit in a common patch. -/
def Shared (f : X → Y → Bool)
    (L : (Fin m → Z) → Finset X) (M : (Fin m → Z) → Finset Y)
    (W : Words Z m) (S : Finset (Fin m)) (c b a : ℕ) :=
  ∃ V T R C, Trace W V S T b a ∧ Relay.Patch f R C c ∧
    ∀ w ∈ V, L w ⊆ R ∧ M w ⊆ C

theorem Shared.pre (u : Shared f L M V T c b a) (q : Trace W V S T d e) :
    Shared f L M W S c (d+b) (e+a) := by
  obtain ⟨U,Q,G,H,v,hp,hs⟩ := u
  exact ⟨U,Q,G,H,q.trans v,hp,hs⟩

theorem Shared.swap (u : Shared f L M W S c b a) :
    Shared (Function.swap f) M L W S c b a := by
  obtain ⟨U,Q,G,H,v,hp,hs⟩ := u
  exact ⟨U,Q,H,G,v,Polar.transpose hp,fun w hw => (hs w hw).symm⟩

theorem Shared.weaken (u : Shared f L M W S c b a) (hd : b ≤ d) (he : a ≤ e) :
    Shared f L M W S c d e := by
  obtain ⟨U,Q,G,H,v,hp,hs⟩ := u
  exact ⟨U,Q,G,H,v.weaken hd he,hp,hs⟩

def Task (Z : Type) [Fintype Z] (m h t : ℕ) : Prop :=
  ∀ {X Y : Type} {f : X → Y → Bool} {D : Deck Z X m h} {E : Deck Z Y m h}
    {R : Finset X} {C : Finset Y} {I : Finset X} {J : Finset Y}
    {L : (Fin m → Z) → Finset X} {M : (Fin m → Z) → Finset Y}
    {W : Words Z m} {S : Finset (Fin m)}, Frame f R C I J → W.Nonempty →
    Frozen W S → Valid f D E R C I J L M W (t+1) →
    Shared f L M W S (t+2) (bill h t I.card) (reads t I.card)

theorem start (Z : Type) [Fintype Z] (m h : ℕ) : Task Z m h 0 := by
  intro X Y f D E R C I J L M W S p hw hs hu
  obtain ⟨w,hx⟩ := hw
  obtain ⟨hl,hm,hp⟩ := hu _ hx
  have hr := capacity (t := 0) (patch_in hp hl.lo hm.lo)
  rw [pow_zero,p.core] at hr
  exact ⟨W,S,R,C,stay ⟨w,hx⟩ hs,small_patch (p.whole.le.trans hr),
    fun w hw => ⟨(hu w hw).1.hi,(hu w hw).2.1.hi⟩⟩

end LogRank.Tally
