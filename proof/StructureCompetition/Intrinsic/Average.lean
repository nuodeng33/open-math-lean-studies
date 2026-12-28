module

public import StructureCompetition.Intrinsic.RegionGraph
public import StructureCompetition.Intrinsic.TracePairs

/-! Vertical interpolation between two points over the same base point stays in the region. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Geometric
open RealProjection SemiGeometry
variable {P E : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} {c : HeightRule P ι} {k : ℕ} {e : P → E} {M R : Set P} {A : Set (c.space k)}

namespace Region
variable (w : Region e c k M R A)

def Allowed (c : HeightRule P ι) (k : ℕ) (R : Set P) (x : P) (s : ℝ) :=
  s ∈ c.vertical k x ∧ (0 < s ∨ x ∈ R)

def put (x : M) (s : ℝ) (hs : Allowed c k R x.val s) : A :=
  ⟨⟨(x.val,⟨s,hs.1.1⟩),hs.1.2⟩,(w.criterion _).mpr ⟨x.property,hs.2⟩⟩

lemma allowed (z : A) :
    Allowed c k R (w.project z).val (c.height k z.val) :=
  ⟨⟨z.val.val.2.property,z.val.property⟩,((w.criterion _).mp z.property).2⟩

variable {w}

def average (s t r : ℝ) := (1-s)*t + s*r

lemma Allowed.average {x : P} {s t : ℝ} (hs : Allowed c k R x s) (ht : Allowed c k R x t)
    (u : I) : Allowed c k R x (Region.average u s t) := by
  have h1 := sub_nonneg.mpr u.property.2
  have h2 := u.property.1
  have hc : (1-(u:ℝ)) + u = 1 := sub_add_cancel _ _
  constructor
  · obtain ⟨a,_,eq⟩ := c.vertical_interval k x
    have h : Convex ℝ (c.vertical k x) := eq.symm ▸ convex_Icc (0:ℝ) a
    exact h hs.1 ht.1 h1 h2 hc
  by_cases hx : x ∈ R
  · exact Or.inr hx
  have h : Convex ℝ (Ioi (0:ℝ)) := convex_Ioi 0
  exact Or.inl (h (hs.2.resolve_right hx) (ht.2.resolve_right hx) h1 h2 hc)

def slide (w : Region e c k M R A) (u : I) (z v : A) (eq : w.project z = w.project v) : A :=
  w.put (w.project z) (average u (c.height k z.val) (c.height k v.val))
    ((w.allowed z).average (eq.symm ▸ w.allowed v) u)

lemma slide_zero (w : Region e c k M R A) (z v : A) (eq : w.project z = w.project v) :
    w.slide 0 z v eq = z := by
  apply w.ext
  · rfl
  change average (↑(0 : I)) (c.height k z.val) _ = _
  simp [average]

lemma slide_one (w : Region e c k M R A) (z v : A) (eq : w.project z = w.project v) :
    w.slide 1 z v eq = v := by
  apply w.ext
  · exact eq
  change average (↑(1 : I)) _ (c.height k v.val) = _
  simp [average]

end Region

end Geometric

end
end StructureCompetition.Intrinsic
