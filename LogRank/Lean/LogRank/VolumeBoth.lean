module

public import LogRank.VolumeMenu
public import LogRank.VolumeExtract

/-! At every remaining budget there is a quantitative gap even for a menu chosen from the entire Grassmannian. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


open StructureCompetition RealMenu
variable [Fintype X] [Fintype Y] {f : X → Y → Bool} {L δ : ℝ} {j : ℕ}

theorem Tough.both (ht : Tough f q L) (hr : (commMatrix f).rank ≤ r)
    (hj : 0 < j) (hq : j ≤ 2^q) (he : price r k δ ≤ L) :
    δ ≤ freeMenuMin f k j := by
  exact le_min (Tough.menu ht hr hj hq he)
    (Tough.menu (Tough.swap ht) ((swap_rank f).trans_le hr) hj hq he)

theorem Tough.advantage (ht : Tough f q L) (hr : (commMatrix f).rank ≤ r)
    (hk : 0 < k) (hj : 0 < j) (hq : j ≤ 2^q) (he : price r k δ ≤ L) :
    δ ≤ W (freeStrategy Y k) (targets f) j - W_inf (freeStrategy Y k) (targets f) := by
  rw [freeMenu_adaptive f hk,sub_zero]
  exact Tough.menu ht hr hj hq he

def gap (r k : ℕ) (L : ℝ) := (L - √((k:ℝ)+1))/(2*√((r:ℝ)+1))

theorem price_gap (r k : ℕ) (L : ℝ) : price r k (gap r k L) = L := by
  unfold price gap
  have h : √((r:ℝ)+1) ≠ 0 := by positivity
  field_simp
  ring

theorem Tough.tighten [Fintype I] [Fintype J] (ht : Tough f q L)
    (hr : (commMatrix f).rank ≤ r) (l : I ↪ X) (e : J ↪ Y)
    (hl : Fintype.card X ≤ 2^h*Fintype.card I) (hb : Fintype.card Y ≤ 2^h*Fintype.card J)
    (hh : h ≤ q) (hj : 0 < j) (hn : j ≤ 2^(q-h)) :
    gap r k L ≤ freeMenuMin (fun i u => f (l i) (e u)) k j := by
  let g := fun i u => f (l i) (e u)
  have hu : Tough g (q-h) L :=
    Tough.restrict (g := f) (q := q) (L := L) (h' := h) (s := q-h) ht l e hl hb (by omega)
  have hr' : (commMatrix g).rank ≤ r := (rank_pullInputs f l e).trans hr
  exact Tough.both (f := g) (q := q-h) (L := L) hu hr' hj hn (price_gap r k L).le

end LogRank.Volume
