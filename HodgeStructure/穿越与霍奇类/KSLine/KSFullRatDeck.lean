import KSFullRatFixed
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

namespace KSGram
open KSFull KSClifford KSTorus Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev Lattice := C → ℤ
abbrev Base := T C

def deck (P : M32) : Lattice →+ P.Space where
  toFun a := P.home (lattice a)
  map_zero' := by
    have e := P.homeAdd 0 0
    change P.home (lattice 0) = 0
    rw [show lattice (0:Lattice) = 0 by funext i; simp [lattice]]
    simpa using e.symm
  map_add' a b := by
    change P.home (lattice (a+b)) = _
    rw [show lattice (a+b) = lattice a + lattice b by funext i; simp [lattice],P.homeAdd]

theorem deckExplicit (P : M32) (a : Lattice) : deck P a = P.home (lattice a) := rfl

theorem deckInjective (P : M32) : Function.Injective (deck P) := by
  intro a b h
  have e := P.home.injective h
  funext i
  have k : (a i:ℝ) = (b i:ℝ) := congrFun e i
  exact_mod_cast k

theorem kernel (P : M32) (x : P.Space) : P.exp x = 0 ↔ ∃ m, deck P m = x := by
  change proj (P.home.symm x) = 0 ↔ _
  rw [kernelProj]
  exact exists_congr fun a => P.home.eq_symm_apply

theorem deckTrivial (P : M32) (a : Lattice) (z : P.Space) :
    P.exp (z + deck P a) = P.exp z := by
  rw [map_add,(kernel P _).mpr ⟨a,rfl⟩,add_zero]

theorem charts (P : M32) (i : Base) {x : Base} (h : x ∈ (P.chart i).source) :
    P.exp (P.chart i x) = x := by
  rw [←P.chartInverse i]
  exact (P.chart i).left_inv h

def overlap (P : M32) (i j : Base) := (P.chart i).source ∩ (P.chart j).source

theorem differenceLattice (P : M32) (i j : Base) {x : Base} (h : x ∈ overlap P i j) :
    ∃ m, deck P m = P.chart j x - P.chart i x :=
  (kernel P _).mp (by rw [map_sub,charts P i h.1,charts P j h.2,sub_self])

def shift (P : M32) (i j x : Base) : Lattice := by
  classical
  exact if h : x ∈ overlap P i j then Classical.choose (differenceLattice P i j h) else 0

theorem shiftChart (P : M32) (i j : Base) {x : Base} (h : x ∈ overlap P i j) :
    deck P (shift P i j x) = P.chart j x - P.chart i x := by
  rw [shift,dite_eq_left h]
  exact Classical.choose_spec (differenceLattice _ _ _ h)

theorem shiftSelf (P : M32) (i : Base) {x : Base} (h : x ∈ (P.chart i).source) :
    shift P i i x = 0 := by
  apply deckInjective P
  rw [shiftChart P i i ⟨h,h⟩,map_zero,sub_self]

theorem shiftPlus (P : M32) (i j k : Base) {x : Base} (h : x ∈ overlap P i j)
    (e : x ∈ (P.chart k).source) :
    shift P i j x + shift P j k x = shift P i k x := by
  apply deckInjective P
  rw [map_add,shiftChart P i j h,shiftChart P j k ⟨h.2,e⟩,shiftChart P i k ⟨h.1,e⟩]
  abel

end
end KSGram
