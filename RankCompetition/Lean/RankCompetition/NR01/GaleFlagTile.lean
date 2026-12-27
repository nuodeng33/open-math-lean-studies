module

public import RankCompetition.NR01.GaleFlagMarkedOdd

/-!
# Three rectangles with disjoint positions survive the loss of one mark per side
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

structure Tile (L : ℕ) where
  a : Fin L
  b : Fin L
  i : Fin L
  j : Fin L
  k : Fin 9

namespace Tile

variable {u v r s t : Tile L}

def cross (a b c d : Fin L) : Prop := a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

def apart (u v : Tile L) : Prop := cross u.a u.b v.a v.b ∧ cross u.i u.j v.i v.j

def hole (f : Fin n ↪ Fin L) (a b : Fin L) := ¬filled f a ∨ ¬filled f b

theorem not_both (hl : L ≤ n+1) {a b c d : Fin L} (h : cross a b c d)
    (hx : hole f a b) (hy : hole f c d) : False := by
  rcases hx with x|x <;> rcases hy with y|y
  · exact h.1 (one_missing hl x y)
  · exact h.2.1 (one_missing hl x y)
  · exact h.2.2.1 (one_missing hl x y)
  exact h.2.2.2 (one_missing hl x y)

def missed (f g : Fin n ↪ Fin L) (r : Tile L) : Prop := hole f r.a r.b ∨ hole g r.i r.j

theorem pigeonhole (hl : L ≤ n+1) (hrs : apart r s) (hrt : apart r t) (hst : apart s t)
    (hr : missed f g r) (hs : missed f g s) (ht : missed f g t) : False := by
  rcases hr with x|y
  · have hs' := hs.resolve_left (not_both hl hrs.1 x)
    have ht' := ht.resolve_left (not_both hl hrt.1 x)
    exact not_both hl hst.2 hs' ht'
  have hs' := hs.resolve_right (not_both hl hrs.2 y)
  have ht' := ht.resolve_right (not_both hl hrt.2 y)
  exact not_both hl hst.1 hs' ht'

variable [NeZero L]

def valid (X Y : Fin L → Face) (r : Tile L) : Prop :=
  separate r.a r.b ∧ separate r.i r.j ∧ FullRect (X r.a) (X r.b) (Y r.i) (Y r.j)

def three (X Y : Fin L → Face) : Prop :=
  ∃ r s t : Tile L, valid X Y r ∧ valid X Y s ∧ valid X Y t ∧
    apart r s ∧ apart r t ∧ apart s t

theorem forbidden_three (hL : 3 ≤ L) (hl : L ≤ 26)
    {p : Pair 25 9} {f g : Fin 25 ↪ Fin L}
    (hx : ∀ z, Labeled p z (X (f z))) (hy : ∀ z, Labeled p.flip z (Y (g z)))
    (he : ∀ z, Disjoint (X z) (Y z)) (he' : ∀ z, Disjoint (X (z+1)) (Y z)) :
    ¬three X Y := by
  have miss : ∀ r, valid X Y r → missed f g r := by
    intro u h
    have h' := if_filled (by decide) (by decide) (by decide) hl hL hx hy he he'
      h.1 h.2.1 h.2.2
    unfold missed hole
    tauto
  rintro ⟨r,s,t,hr,hs,ht,hrs,hrt,hst⟩
  exact pigeonhole hl hrs hrt hst (miss r hr) (miss s hs) (miss t ht)

end Tile

theorem filled_all (f : Fin n ↪ Fin n) (i : Fin n) : filled f i :=
  (Finite.injective_iff_surjective.mp f.injective) i

theorem forbidden_one {X Y : Fin 25 → Face}
    {p : Pair 25 9} {f g : Fin 25 ↪ Fin 25}
    (hx : ∀ z, Labeled p z (X (f z))) (hy : ∀ z, Labeled p.flip z (Y (g z)))
    (he : ∀ z, Disjoint (X z) (Y z)) (he' : ∀ z, Disjoint (X (z+1)) (Y z))
    {r : Tile 25} (h : r.valid X Y) : False :=
  if_filled (by decide) (by decide) (by decide) (by decide) (by decide) hx hy he he'
    h.1 h.2.1 h.2.2 ⟨filled_all _ _,filled_all _ _,filled_all _ _,filled_all _ _⟩

end Minor


end RankCompetition.NR01.Gale.Flag
