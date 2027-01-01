import QuadricReadPick
import Mathlib.Tactic.Abel

noncomputable section

namespace QuadricRead

variable {G H B : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup B]

/-- Consequences of an exact sequence with involution acting trivially on
the flanking groups. The source need not be uniquely divisible. -/
structure Reflected (G H B : Type*) [AddCommGroup G] [AddCommGroup H] [AddCommGroup B] where
  ch : G →+ H
  boundary : H →+ B
  s : G →+ G
  u : H →+ H
  inv : ∀ g, s (s g) = g
  compat : ∀ g, ch (s g) = u (ch g)
  exact : ∀ h, boundary h = 0 → ∃ x, ch x = h
  left : ∀ x, ch x = 0 → s x = x
  right : ∀ h, boundary (u h) = boundary h

variable (C : Reflected G H B)

theorem same_diff {x y : G} (h : C.ch x = C.ch y) :
    x - C.s x = y - C.s y := by
  have a := C.left (x-y) (by rw [map_sub,h,sub_self])
  rw [map_sub] at a
  calc
    _ = x - y - (C.s x - C.s y) + (y - C.s y) := by abel
    _ = _ := by rw [a,sub_self,zero_add]

theorem diff_lifts (x : H) : ∃ y, C.ch y = x - C.u x :=
  C.exact _ (by rw [map_sub,C.right,sub_self])

def preimage (x : H) : G := Classical.choose (diff_lifts C x)

theorem ch_preimage (x : H) : C.ch (preimage C x) = x - C.u x :=
  Classical.choose_spec (diff_lifts C x)

def doubleDiff : H →+ G :=
  AddMonoidHom.mk' (fun x => preimage C x - C.s (preimage C x)) (by
    intro x y
    have h : C.ch (preimage C (x+y)) = C.ch (preimage C x + preimage C y) := by
      rw [ch_preimage,map_add,map_add,ch_preimage,ch_preimage,add_sub_add_comm]
    exact (same_diff C h).trans (by rw [map_add,add_sub_add_comm]))

theorem double_eq (x : H) {y : G} (hy : C.ch y = x - C.u x) :
    doubleDiff C x = y - C.s y :=
  same_diff C ((ch_preimage C x).trans hy.symm)

theorem negative (x : H) : C.s (doubleDiff C x) = -doubleDiff C x := by
  rw [double_eq C x (ch_preimage C x),map_sub,C.inv,neg_sub]

theorem double_formula (x : H) : C.ch (doubleDiff C x) =
    (x - C.u x) - C.u (x - C.u x) := by
  rw [double_eq C x (ch_preimage C x),map_sub,C.compat,ch_preimage]

theorem diff_natural {G' H' B' : Type*}
    [AddCommGroup G'] [AddCommGroup H'] [AddCommGroup B']
    (C' : Reflected G' H' B') (f : G →+ G') (g : H →+ H')
    (hs : ∀ y, f (C.s y) = C'.s (f y)) (hu : ∀ y, g (C.u y) = C'.u (g y))
    (he : ∀ y, C'.ch (f y) = g (C.ch y)) (x : H) :
    f (doubleDiff C x) = doubleDiff C' (g x) := by
  have h : C'.ch (f (preimage C x)) = g x - C'.u (g x) := by
    rw [he,ch_preimage,map_sub,hu]
  rw [double_eq C' (g x) h,double_eq C x (ch_preimage C x),map_sub,hs]

theorem diff_twist (f : G →+ G) (hs : ∀ y, f (C.s y) = C.s (f y))
    (x : H) (h : ∀ y, C.ch y = x - C.u x → C.ch (f y) = C.ch y) :
    f (doubleDiff C x) = doubleDiff C x := by
  rw [double_eq C x (ch_preimage C x),map_sub,hs]
  exact same_diff C (h _ (ch_preimage C x))

theorem diff_reduced {J : Type*} [AddCommGroup J] (f : G →+ J)
    (hs : ∀ y, f (C.s y) = f y) (x : H) :
    f (doubleDiff C x) = 0 := by
  rw [double_eq C x (ch_preimage C x),map_sub,hs,sub_self]

end QuadricRead
