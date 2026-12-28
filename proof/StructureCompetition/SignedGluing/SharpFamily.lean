module

public import StructureCompetition.SignedGluing.TwoScale

/-!
# Simultaneous sharpness with arbitrary endpoint residues

SIGNED-GLUING.md §3. The estimates are uniform as both the radial
parameter and the relative difference vary. The two endpoint targets
and every competing program are kept in the full coefficient norm.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def sameSign (a b : ℝ) := ∃ σ, 0 ≤ orient σ a ∧ 0 ≤ orient σ b

def SharpAt (K e d : ℝ) (x : Params) :=
  ∀ R : Prefix → Prop, (∀ P : Prefix, P.h ≠ 0 → R P) →
    Comparable K (epsilon (trials x)) e ∧
    Comparable K (commonCost R (trials x)) d ∧ Comparable K (jointError x) d

theorem position_factor : separationFactor (-1) 1 = 3 := by norm_num [separationFactor]

theorem sharp_family :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ δ > (0:ℝ), ∀ r a b : ℝ,
      Small r a b → r < δ → |a|+|b-a| = 1 → sameSign a b →
      SharpAt K (|b-a| * r^2) (|b-a| * r) (signedParams r a b) := by
  obtain ⟨I,hI,hi⟩ := individual_upper
  obtain ⟨J,hJ,δ,hδ,hj⟩ := joint_lower
  obtain ⟨C,hC,hc⟩ := signed_gluing test_compact test_domain
  refine ⟨sharpFactor I J C,sharpFactor_one hI J C,δ,hδ,?_⟩
  intro r a b h hr he hs R hR
  let x := signedParams r a b
  have hx : x ∈ exampleBox := h.in_box h.left
  have hp := (hc _ _ (trials_box hx) (trials_weak hx) R hR).2
  rw [example_eta] at hp
  have hu := joint_common (show (-1:ℝ) ≠ 1 by norm_num)
    (highAt x) (lowAt x) (examplePrefix x.1).H (examplePrefix x.1).H hR
  rw [position_factor] at hu
  exact two_scale he (abs_nonneg _) h.pos hI hJ hC (epsilon_nonneg (trials x))
    (show 0 ≤ commonCost R (trials x) from Metric.infDist_nonneg)
    (show 0 ≤ jointError x from Metric.infDist_nonneg)
    (hi r a b h hs) (hj r a b h hr) hu hp

end
end StructureCompetition.SignedGluing
