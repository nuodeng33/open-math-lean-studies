module

public import StructureCompetition.SignedGluing.Infinity

/-!
# Trapping all possible affine solutions near the two simple roots

SIGNED-GLUING.md §3 and FIVE-JOINT.md §4. Use the first test for
local uniqueness and both tests on a compact set to rule out other
finite positions.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def SimpleAt (z : Panel) (a : ℝ) :=
  1 < |slopeAt z a a| ∧ denominator (arcRows z a) ≠ 0

structure TwoRoots (z : Panel) : Prop where
  last : fifth z ≠ 0
  nonzero : z.1.2.2 ≠ 0
  roots : ∀ t, primaryAt z t = 0 → secondaryAt z t = 0 → t = -1 ∨ t = 1
  left : SimpleAt z (-1)
  right : SimpleAt z 1

theorem primary_smooth : ContDiff ℝ 1 (fun p : Panel × ℝ => primaryAt p.1 p.2) := by
  unfold primaryAt testA tri arcRows
  fun_prop

theorem secondary_continuous : Continuous (fun p : Panel × ℝ => secondaryAt p.1 p.2) := by
  unfold secondaryAt testB arcRows
  fun_prop

variable {z : Panel} {r : ℝ}

theorem TwoRoots.tube (h : TwoRoots z) (hr : 0 < r) (R : ℝ) :
    ∀ᶠ w in 𝓝 z, ∀ t : ℝ, |t| ≤ R → HasSquare w t →
      dist t (-1) < r ∨ dist t 1 < r := by
  let U := {p : Panel × ℝ | primaryAt p.1 p.2 ≠ 0 ∨ secondaryAt p.1 p.2 ≠ 0 ∨
    dist p.2 (-1) < r ∨ dist p.2 1 < r}
  have ho : IsOpen U :=
    (isOpen_ne_fun primary_smooth.continuous continuous_const).union
      ((isOpen_ne_fun secondary_continuous continuous_const).union
        ((isOpen_lt (continuous_snd.dist continuous_const) continuous_const).union
          (isOpen_lt (continuous_snd.dist continuous_const) continuous_const)))
  have hi : ({z} : Set Panel) ×ˢ Set.Icc (-R) R ⊆ U := by
    rintro ⟨p,t⟩ ⟨hp,_⟩
    change p = z at hp
    subst p
    by_cases h₁ : primaryAt z t = 0
    · by_cases h₂ : secondaryAt z t = 0
      · right;right
        rcases h.roots t h₁ h₂ with rfl|rfl
        · exact Or.inl (by simpa using hr)
        exact Or.inr (by simpa using hr)
      exact Or.inr (Or.inl h₂)
    exact Or.inl h₁
  obtain ⟨A,B,ha,_,hz,hb,hu⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc ho hi
  filter_upwards [ha.mem_nhds (hz (Set.mem_singleton z))] with w hw
  intro t ht he
  have hh := hu (show (w,t) ∈ A ×ˢ B from ⟨hw,hb (abs_le.mp ht)⟩)
  exact (hh.resolve_left (not_not.mpr he.passes.1)).resolve_left (not_not.mpr he.passes.2)

end
end StructureCompetition.SignedGluing
