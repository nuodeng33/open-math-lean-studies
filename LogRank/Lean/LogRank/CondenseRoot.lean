module

public import LogRank.CondenseSupport

/-! The two lists form one word over a product alphabet. A single counting bound controls all adaptive choices of protocol. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Condense

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {w : Word X Y m} {K : Box X Y}
  {S T : Finset (Fin m)} {p : Rule X Y m}

variable [Fintype X] [Fintype Y]

def visible (p : Rule X Y m) (w : Word X Y m) : Finset (X × Y) :=
  let B := p w (univ,univ)
  B.1 ×ˢ B.2

def records (f : X → Y → Bool) (m c d : ℕ) :=
  (pool f m c d).image visible

def noise (f : X → Y → Bool) (m c d : ℕ) :=
  Subtable.bad (records f m c d)

theorem inspect (hp : p ∈ pool f m c d) : Subtable.Reads (visible p) (cost c d) := by
  obtain ⟨S,hs,h⟩ := supports hp
  exact ⟨S,hs,fun w v hv => by unfold visible;rw [h w v hv]⟩

def Room (m c d k : ℕ) :=
  cost c d+16*(k+(height m+2)*cost c d) < m

theorem rare [Nonempty X] [Nonempty Y] (f : X → Y → Bool) (h : Room m c d k) :
    2^k * (noise f m c d).card < Fintype.card (Word X Y m) := by
  apply Subtable.rare (records f m c d) (card_image_le.trans (count f m c d)) _ h
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  exact inspect hb

theorem root (hd : (commMatrix f).rank ≤ d) (hc : Computes (sample f w) c) :
    Works f w (univ,univ) univ univ c d := by
  obtain ⟨P,he,hp⟩ := hc
  exact extend P hp (fun i _ j _ => congrFun (congrFun he i) j)
    ⟨fun _ _ => mem_univ _,fun _ _ => mem_univ _⟩ ((rank_pullInputs f _ _).trans hd)

end LogRank.Condense
