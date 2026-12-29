module

public import LogRank.VolumeProtocol
public import LogRank.VolumeBridge

/-! The same original restriction witnesses determinants and stable row and column obstructions at all remaining budgets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real

variable [Fintype X] [Fintype Y] {f : X → Y → Bool} {B : ℝ}

structure Strong (f : X → Y → Bool) (r q : ℕ) (B : ℝ) : Prop where
  rank : (commMatrix f).rank ≤ r
  det : LargeMinor f B
  rows : Resistant f r q (8*B*height (r+1))
  cols : Resistant (Function.swap f) r q (8*B*height (r+1))

theorem Tough.strong (ht : Tough f q (8*B*height (r+1))) (hr : (commMatrix f).rank ≤ r)
    (hb : 0 ≤ B) : Strong f r q B := by
  exact ⟨hr,Tough.minor ht hb hr,Tough.resists ht hr,
    Tough.resists (Tough.swap ht) ((swap_rank f).trans_le hr)⟩

def Persistent (f : X → Y → Bool) (r q : ℕ) (B : ℝ) :=
  ∀ {U V : Type} [Fintype U] [Fintype V] (x : U ↪ X) (y : V ↪ Y) {h : ℕ},
    h ≤ q → Fintype.card X ≤ 2^h*Fintype.card U → Fintype.card Y ≤ 2^h*Fintype.card V →
    Strong (fun i j => f (x i) (y j)) r (q-h) B

theorem Tough.persistent (ht : Tough f q (8*B*height (r+1)))
    (hr : (commMatrix f).rank ≤ r) (hb : 0 ≤ B) : Persistent f r q B := by
  intro U V _ _ x y h hh hx hy
  let g := fun i j => f (x i) (y j)
  have hu : Tough g (q-h) (8*B*height (r+1)) :=
    Tough.restrict (g := f) (q := q) (h' := h) (s := q-h) ht x y hx hy (by omega)
  exact Tough.strong (f := g) hu ((rank_pullInputs f x y).trans hr) hb

theorem robust_family (hr : (commMatrix f).rank ≤ r) (hb : 1 ≤ B)
    (hd : cost r q (8*B*height (r+1)) < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (e : J ↪ Y),
      Persistent (fun i j => f (l i) (e j)) r q B := by
  obtain ⟨I,J,_,_,_,_,l,e,ht⟩ := extract hr (two_height hb r) hd
  exact ⟨I,J,‹_›,‹_›,‹_›,‹_›,l,e,Tough.persistent (f := fun i j => f (l i) (e j))
    ht ((rank_pullInputs f l e).trans hr) (zero_le_one.trans hb)⟩

end LogRank.Volume
