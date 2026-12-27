module

public import RankCompetition.NR01.GaleFlagTile
public import RankCompetition.NR01.GaleFlagSkip

/-!
# Testing disjoint rectangles by their position masks
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace Minor

open Gon

variable {n L : ℕ} {p : Pair n 9} {X Y : Fin L → Face} {f g : Fin n ↪ Fin L}

namespace Tile

variable [NeZero L] {u v r s t : Tile L} {w : ℕ}

def ok (w : ℕ) (r : Tile L) : Bool :=
  ((r.a != r.b) && (r.a != r.b+1) && (r.b != r.a+1)) &&
  ((r.i != r.j) && (r.i != r.j+1) && (r.j != r.i+1)) &&
  spot w r.a r.b r.i r.j r.k

theorem ok_sound (h : ok w r) : valid (encodedX L w) (encodedY L w) r := by
  simp only [ok,Bool.and_eq_true,bne_iff_ne] at h
  exact ⟨⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2⟩,⟨h.1.2.1.1,h.1.2.1.2,h.1.2.2⟩,spot_sound h.2⟩

def apartTest (u v : Tile L) : Bool :=
  ((u.a != v.a) && (u.a != v.b) && (u.b != v.a) && (u.b != v.b)) &&
  ((u.i != v.i) && (u.i != v.j) && (u.j != v.i) && (u.j != v.j))

omit [NeZero L] in
theorem apart_sound (h : apartTest u v) : apart u v := by
  simp only [apartTest,Bool.and_eq_true,bne_iff_ne] at h
  exact ⟨⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2⟩,⟨h.2.1.1.1,h.2.1.1.2,h.2.1.2,h.2.2⟩⟩

def test (w : ℕ) (r s t : Tile L) : Bool :=
  (ok w r && ok w s && ok w t) && (apartTest r s && apartTest r t && apartTest s t)

theorem test_sound (h : test w r s t) : three (encodedX L w) (encodedY L w) := by
  simp only [test,Bool.and_eq_true] at h
  exact ⟨r,s,t,ok_sound h.1.1.1,ok_sound h.1.1.2,ok_sound h.1.2,
    apart_sound h.2.1.1,apart_sound h.2.1.2,apart_sound h.2.2⟩

end Tile

variable [NeZero L]

def Puzzle (p : Pair n 9) (X Y : Fin L → Face) : Prop :=
  (∀ z, Disjoint (X z) (Y z)) ∧ (∀ z, Disjoint (X (z+1)) (Y z)) ∧
    ∃ f g : Fin n ↪ Fin L, (∀ z, Labeled p z (X (f z))) ∧
      (∀ z, Labeled p.flip z (Y (g z)))

omit [NeZero L] in
theorem size {f : Fin n ↪ Fin L} : n ≤ L := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective

omit [NeZero L] in
theorem no_twenty_five (hn : 25 ≤ n) {X Y : Fin 25 → Face}
    (h : Puzzle p X Y) {r : Tile 25} (hr : Tile.valid X Y r) : False := by
  obtain ⟨he,he',f,g,hx,hy⟩ := h
  have en := le_antisymm (size (f:=f)) hn
  subst n
  exact forbidden_one hx hy he he' hr

omit [NeZero L] in
theorem no_twenty_six (hn : 25 ≤ n) {X Y : Fin 26 → Face}
    (h : Puzzle p X Y) (hr : Tile.three X Y) (hs : TwentySix.Skip X Y) : False := by
  obtain ⟨he,he',f,g,hx,hy⟩ := h
  have en : n = 25 ∨ n = 26 := by have := size (f:=f);omega
  rcases en with rfl|rfl
  · exact Tile.forbidden_three (by decide) (by decide) hx hy he he' hr
  exact TwentySix.forbidden_of_marks hx hy he he' hs

end Minor


end RankCompetition.NR01.Gale.Flag
