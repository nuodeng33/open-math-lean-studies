module

public import StructureCompetition.PencilSelection.MixedRows

/-!
# Eliminate the quartic coefficients without dividing by the shift

PAIR-OBSTRUCTION.md (4) and (6). Nonzero A and B suffice even if
the limiting shift or constant coefficient fails to converge. The
middle determinant column can be chosen arbitrarily at this stage.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def alphaQ (r : ℕ → ℝ) := r 2 - (r 9+r 2*r 7+r 3*r 6)/(2*r 7)
def betaQ (r : ℕ → ℝ) := r 3 - (r 9+r 2*r 7+r 3*r 6)/(2*r 6)

def threeMinor (A B m u v x y k : ℝ) :=
  A*v*k - B*u*k + m*(u*y-v*x)

def pairedMinor (r : ℕ → ℝ) (u v k m : ℝ) :=
  threeMinor (r 6) (r 7) m (u-r 2-alphaQ r) (v-r 3-betaQ r)
    (r 10+alphaQ r*r 8+betaQ r*r 7) (r 11+alphaQ r*r 9+betaQ r*r 8) k

variable {r : ℕ → ℝ} {a b s γ m k : ℝ}

theorem MixedRows.symmetric (h : MixedRows r a b s γ) :
    (r 2-a)*r 7 = (r 3-b)*r 6 := by
  rw [h.row6,h.row7]
  ring

theorem MixedRows.parameters (h : MixedRows r a b s γ) (ha : r 6 ≠ 0) (hb : r 7 ≠ 0) :
    alphaQ r = a ∧ betaQ r = b := by
  constructor
  · unfold alphaQ
    field_simp
    linarith only [h.row9,h.symmetric]
  unfold betaQ
  field_simp
  linarith only [h.row9,h.symmetric]

theorem MixedRows.minor (h : MixedRows r a b s γ) (ha : r 6 ≠ 0) (hb : r 7 ≠ 0)
    (hk : k+s*m=0) (u v : ℝ) : pairedMinor r u v k m = 0 := by
  obtain ⟨h₁,h₂⟩ := h.parameters ha hb
  rw [pairedMinor,h₁,h₂,threeMinor,eq_neg_of_add_eq_zero_left h.row10,
    eq_neg_of_add_eq_zero_left h.row11,eq_neg_of_add_eq_zero_left hk]
  ring

theorem threeMinor_column (A B m u v x y k l : ℝ) :
    threeMinor A B m u v (x+l*u) (y+l*v) k = threeMinor A B m u v x y k := by
  unfold threeMinor
  ring

end
end StructureCompetition.PencilSelection
