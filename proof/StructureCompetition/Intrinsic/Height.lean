module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Algebra.Ring.Real

/-! A closed region above the zero section, with a proper first projection. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

structure HeightRule (P ι : Type*) [TopologicalSpace P] where
  r : ι → P → ℝ
  h : ι → P → ℝ
  cr : ∀ i, Continuous (r i)
  ch : ∀ i, Continuous (h i)
  nr : ∀ i x, 0 ≤ r i x
  nh : ∀ i x, 0 ≤ h i x
  cap : ∀ i x, h i x ≤ 1

namespace HeightRule

variable {P ι : Type*} [TopologicalSpace P] (c : HeightRule P ι) (k : ℕ)

def domain : Set P := {x | ∀ i, c.r i x = 0 → c.h i x = 0}

def space : Set (P × I) := {z | ∀ i, (z.2 : ℝ) * c.h i z.1 ^ k ≤ c.r i z.1}

def project (z : c.space k) := z.val.1

def height (z : c.space k) : ℝ := z.val.2.val

def base (x : P) : c.space k :=
  ⟨(x,0),fun i => by simpa using c.nr i x⟩

def positive : Set (c.space k) := {z | 0 < c.height k z}

theorem closed : IsClosed (c.space k) := by
  rw [space,Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le
    ((continuous_subtypeVal.comp continuous_snd).mul (((c.ch i).comp continuous_fst).pow k))
    ((c.cr i).comp continuous_fst)

theorem continuous_project : Continuous (c.project k) :=
  continuous_fst.comp continuous_subtypeVal

theorem continuous_height : Continuous (c.height k) :=
  continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)

theorem continuous_base : Continuous (c.base k) :=
  (continuous_id.prodMk continuous_const).subtype_mk _

theorem section_id : c.project k ∘ c.base k = id := rfl

theorem onto : Function.Surjective (c.project k) := fun x => ⟨c.base k x,rfl⟩

theorem proper : IsProperMap (c.project k) := by
  have h : IsProperMap (Prod.fst : P × I → P) := isProperMap_fst_of_compactSpace
  exact h.comp (c.closed k).isClosedEmbedding_subtypeVal.isProperMap

theorem positive_open : IsOpen (c.positive k) :=
  isOpen_lt continuous_const (c.continuous_height k)

end HeightRule

end
end StructureCompetition.Intrinsic
