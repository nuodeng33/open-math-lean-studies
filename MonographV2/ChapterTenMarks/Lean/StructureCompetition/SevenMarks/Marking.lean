module

public import StructureCompetition.SevenMarks.Oriented

/-!
# All unordered markings and their vertical kernels

SEVEN-MARK-BOUND-CHECK.md §§1–2. On the reciprocal chart write the
root as W+x d. The divided incidence is tangent(W,d)+x Q(d)=step+x base.
Thus the definition tests the derivative also in the moving position.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

abbrev Marking := Option ℝ × Quad

def Curve.accepts (y : Curve) : Option ℝ → Quad → Prop
  | none, d => y.step = tangent y.axes y.W d
  | some t, z => y.atRow t = Q y.axes z ∧ oriented z

def Curve.markings (y : Curve) : Set Marking := {m | y.accepts m.1 m.2}

def rigid (s : Axes) (z : Quad) (v : Six) :=
  ∀ (ρ : ℝ) (d : Quad), tangent s z d = ρ • v → ρ = 0 ∧ d = origin

def Curve.velocity (y : Curve) (t : ℝ) := y.step+(2*t) • Q y.axes y.W

def Curve.regular (y : Curve) : Option ℝ → Quad → Prop
  | none, d => rigid y.axes y.W (y.base-Q y.axes d)
  | some t, z => rigid y.axes z (y.velocity t)

def Curve.usable (y : Curve) : Set Marking :=
  {m | m ∈ y.markings ∧ y.regular m.1 m.2}

def Curve.controlled (y : Curve) (U : Set Marking) :=
  U ⊆ y.markings ∧ (y.markings.Finite ∨ U ⊆ y.usable)

variable (y : Curve)

theorem Curve.finite_control (h : y.markings.Finite) : y.controlled y.markings :=
  ⟨Set.Subset.rfl,.inl h⟩

theorem Curve.regular_control : y.controlled y.usable :=
  ⟨fun _ hm => hm.1,.inr Set.Subset.rfl⟩

theorem Curve.projection : Prod.fst '' y.markings = y.positions := by
  ext p
  constructor
  · rintro ⟨⟨_|t,z⟩,h,rfl⟩
    · exact ⟨z,h⟩
    exact ⟨z,h.1⟩
  cases p with
  | none =>
    rintro ⟨d,h⟩
    exact ⟨(none,d),h,rfl⟩
  | some t =>
    rintro ⟨z,h⟩
    rcases oriented_or z with e|e
    · exact ⟨(some t,z),⟨h,e⟩,rfl⟩
    exact ⟨(some t,flip z),⟨h.trans (flip_square _ _).symm,e⟩,rfl⟩

theorem rigid.kernel {s : Axes} {z : Quad} {v : Six} (h : rigid s z v)
    {d : Quad} (hd : tangent s z d = 0) : d = origin :=
  (h 0 d (by rw [zero_smul,hd])).2

end
end StructureCompetition.SevenMarks
