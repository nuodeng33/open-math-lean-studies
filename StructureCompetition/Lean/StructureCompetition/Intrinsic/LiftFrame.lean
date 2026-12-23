module

public import StructureCompetition.Intrinsic.FamilyDistances

/-! Compact patches and semialgebraic lifting data on the ambient parameter space. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Lift
open RealProjection SemiGeometry Metric Module
open scoped Classical
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ι : Type} {c : HeightRule E ι} {f : E → Y} {L : Set Y}

structure Data (c : HeightRule E ι) (f : E → Y) (L : Set Y) : Prop where
  rule : Definable c
  balls : Balls Y
  target : Semi (fun y => y ∈ L)
  graph : Semi (fun z : E × Y => z.1 ∈ c.domain ∧ f z.1 = z.2)
  closed : IsClosed L
  cont : ContinuousOn f c.domain
  maps : MapsTo f c.domain L
  push : ∀ x ∈ c.domain, ∀ U ∈ 𝓝 x, f '' (U ∩ c.domain) ∈ 𝓝[L] (f x)

def patch (c : HeightRule E ι) (J : Finset ι) (x : E) (R : ℝ) :=
  {v | gap v x ≤ R ∧ ∀ i ∈ J, c.r i v = 0 ∧ c.h i v = 0}

def centerSet (c : HeightRule E ι) (f : E → Y) (J : Finset ι) (x : E) (R : ℝ) :=
  f '' (patch c J x R ∩ c.domain)

def far (c : HeightRule E ι) (J : Finset ι) (x : E) (R : ℝ) :=
  ∀ v, gap v x ≤ R → ∀ i, i ∉ J → 0 < c.r i v

def narrow (c : HeightRule E ι) (J : Finset ι) (x : E) (R s : ℝ) :=
  {v | gap v x < R ∧ ∀ i ∈ J, c.h i v < s}

def buffer (c : HeightRule E ι) (J : Finset ι) (x : E) (R : ℝ) (N k : ℕ) (t a : ℝ) :=
  {v | gap v x < R ∧ ∀ i ∈ J, c.h i v ^ N < t ∧ a * c.h i v ^ k ≤ c.r i v}

lemma compact_patch (c : HeightRule E ι) (J : Finset ι) (x : E) (R : ℝ) :
    IsCompact (patch c J x R) := by
  have closed : IsClosed {v | ∀ i ∈ J, c.r i v = 0 ∧ c.h i v = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      (isClosed_eq (c.cr i) continuous_const).inter (isClosed_eq (c.ch i) continuous_const)
  have ball : IsCompact {v | gap v x ≤ R} :=
    (coords E).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (coords E x) R)
  exact ball.inter_right closed

variable {J : Finset ι} {x : E} {r R : ℝ}

lemma far.subset (hf : far c J x R) (le : r ≤ R) : patch c J x r ⊆ c.domain := by
  intro v hv i hi
  by_cases h : i ∈ J
  · exact (hv.2 i h).2
  exact False.elim ((hf v (hv.1.trans le) i h).ne' hi)

lemma Data.compact_center (D : Data c f L) (hf : far c J x R) (le : r ≤ R) :
    IsCompact (centerSet c f J x r) := by
  rw [centerSet,inter_eq_self_of_subset_left (hf.subset le)]
  exact (compact_patch c J x r).image_of_continuousOn (D.cont.mono (hf.subset le))

end Lift

end
end StructureCompetition.Intrinsic
