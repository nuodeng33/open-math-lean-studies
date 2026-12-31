import ThimbleFactors
import Mathlib.Algebra.Group.Subgroup.Map

namespace Thimble

variable {E P V W J C : Type*} [AddCommGroup E] [AddCommGroup P]
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup J] [AddCommGroup C]

/-- The integral relative group E still contains lifts of torsion
classes in P. A filtered integral lift can only be zero. -/
structure Period (E P V W J : Type*) [AddCommGroup E] [AddCommGroup P]
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup J] where
  abs : E →+ P
  inc : V →+ E
  betti : E →+ W
  lattice : V →+ W
  modL : W →+ J
  normal : P →+ J
  onto : Function.Surjective abs
  vertical : ∀ v, abs (inc v) = 0
  compat : ∀ v, betti (inc v) = lattice v
  no_integral : ∀ x, betti x = 0 → x = 0
  kernel : ∀ y, modL y = 0 → ∃ v, lattice v = y
  evaluate : ∀ x, modL (betti x) = normal (abs x)

variable (D : Period E P V W J)

theorem old_unique (x y : E) (he : D.betti x = D.betti y) : x = y := by
  exact sub_eq_zero.mp (D.no_integral _ (by rw [map_sub,he,sub_self]))

theorem return_injective : Function.Injective D.normal := by
  intro a b hb
  obtain ⟨x,hx⟩ := D.onto (a-b)
  have h0 : D.modL (D.betti x) = 0 := by rw [D.evaluate,hx,map_sub,hb,sub_self]
  obtain ⟨v,hv⟩ := D.kernel _ h0
  have he : D.inc v = x := old_unique D _ _ ((D.compat v).trans hv)
  exact sub_eq_zero.mp (by rw [← hx,← he,D.vertical])

theorem no_shortening (x : P) (m : ℕ) :
    m • D.normal x = 0 ↔ m • x = 0 := by
  rw [← map_nsmul]
  exact ⟨fun h => return_injective D (h.trans (map_zero D.normal).symm),
    fun h => by rw [h,map_zero]⟩

/-- The integral and filtered comparison uses the same boundary at the
two ends of the relative sequence. The sign is absorbed by decoded. -/
structure Comparison (D : Period E P V W J) (C : Type*) [AddCommGroup C] where
  AJ : C →+ J
  decoded : C →+ P
  compare : ∀ c, ∃ x, D.abs x = decoded c ∧ D.modL (D.betti x) = AJ c

variable (B : Comparison D C)

theorem absolute_read (c : C) : B.AJ c = D.normal (B.decoded c) := by
  obtain ⟨x,ht,hs⟩ := B.compare c
  rw [← hs,D.evaluate,ht]

theorem same_reads (c d : C) : B.AJ c = B.AJ d ↔ B.decoded c = B.decoded d := by
  rw [absolute_read D B c,absolute_read D B d]
  exact (return_injective D).eq_iff

theorem exact_orders (c : C) (m : ℕ) : m • B.AJ c = 0 ↔ m • B.decoded c = 0 := by
  rw [absolute_read D B c,no_shortening]

end Thimble
