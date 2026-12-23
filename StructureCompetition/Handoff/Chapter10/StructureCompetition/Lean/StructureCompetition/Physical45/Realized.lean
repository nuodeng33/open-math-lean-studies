module

public import StructureCompetition.Physical45.PhysicalRoot
public import StructureCompetition.Transition45.Eleven

/-! NIL-PHYSICAL-44. Match every root of a compact chart to its actual program and ordinary coefficient factor. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Set Transition45
open scoped Polynomial
noncomputable section

open Marks45

def guards (χ : Normal → Chart) : Set (ℝ × Normal) := {x | Strict (χ x.2)}

namespace Center
variable (y : Center) (χ : Normal → Chart)

def physicalMap (z : ℝ × Normal) : Active := model (y.tableAt z.1) (χ z.2)

def physicalShape (z : ℝ × Normal) : Transition45.Shape := shape (y.tableAt z.1) (χ z.2)

def actualRoots (K : Set Normal) (P : Ambient) (r : ℝ) :=
  {x ∈ K | y.isRoot P r (χ x)}

def actualFactor (P : Ambient) (r : ℝ) (x : Normal) :=
  factor (y.lower (y.scale P r) (χ x))

def counted (K : Set Normal) (m : ℕ) (δ : ℝ) (d : ℝ × Active) :=
  Exact K (y.physicalMap χ) (y.physicalShape χ) (guards χ) m δ d.1 d.2

structure Realized (K : Set Normal) (m : ℕ) (δ : ℝ) (P : Ambient) (r : ℝ) : Prop where
  atlas : y.counted χ K m δ (y.ordinaryPair P r)
  finite : (y.actualRoots χ K P r).Finite
  count : (y.actualRoots χ K P r).ncard = m
  inside : ∀ x ∈ y.actualRoots χ K P r, x ∈ interior K ∧ Strict (χ x)
  programs : ∀ x ∈ y.actualRoots χ K P r, (y.raw P r).natDegree = 44 ∧
    ∃ R, PencilSelection.Program PencilSelection.initial 7 R ∧ y.raw P r ∈ R
  exact_factor : ∀ x ∈ y.actualRoots χ K P r, (y.lower (y.scale P r) (χ x)).natDegree = 20
  apart : ∀ x ∈ y.actualRoots χ K P r, ∀ z ∈ y.actualRoots χ K P r, x ≠ z →
    δ / (‖y.observe‖ + 1) < dist (y.actualFactor χ P r x) (y.actualFactor χ P r z)

theorem realize {P : Ambient} {r B : ℝ} {s : Set (ℝ × Active)}
    {K : Set Normal} {m : ℕ} {δ : ℝ} (hv : y.Valid P r B s)
    (hd : y.counted χ K m δ (y.ordinaryPair P r)) : y.Realized χ K m δ P r := by
  unfold counted at hd
  exact ⟨hd,hd.finite,hd.count,fun x hx => ⟨(hd.valid x hx).1,(hd.valid x hx).2.1⟩,
    fun x hx => y.root_exact hv.2.1 hv.1.leading (z := χ x) (hd.valid x hx).2.1 hx.2,
    fun x _ => (y.lower_head _ (χ x)).degree,fun x hx z hz ne =>
      y.separated_factors (x := χ x) (z := χ z) (τ := y.scale P r) (hd.separated x hx z hz ne)⟩

end Center

end
end StructureCompetition.Physical45
