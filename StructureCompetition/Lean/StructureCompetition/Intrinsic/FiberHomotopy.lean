module

public import StructureCompetition.Intrinsic.VerticalIntervals

/-! A fiberwise strong deformation retraction to the zero section. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace HeightRule
variable {P ι : Type*} [TopologicalSpace P] (c : HeightRule P ι) (k : ℕ)

def shrink (t : I) (z : c.space k) : c.space k :=
  ⟨(c.project k z,⟨(unitInterval.symm t:ℝ) * c.height k z,
    unitInterval.mul_mem (unitInterval.symm t).property z.val.2.property⟩),by
    intro i
    have le : (unitInterval.symm t:ℝ)*c.height k z ≤ c.height k z :=
      mul_le_of_le_one_left z.val.2.property.1 (unitInterval.symm t).property.2
    exact (mul_le_mul_of_nonneg_right le (pow_nonneg (c.nh i (c.project k z)) k)).trans
      (z.property i)⟩

lemma shrink_project (t : I) (z : c.space k) :
    c.project k (c.shrink k t z) = c.project k z := rfl

lemma shrink_zero (z : c.space k) : c.shrink k 0 z = z := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change (unitInterval.symm 0:ℝ) * c.height k z = c.height k z
  simp

lemma shrink_one (z : c.space k) : c.shrink k 1 z = c.base k (c.project k z) := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change (unitInterval.symm 1:ℝ) * c.height k z = 0
  simp

lemma shrink_fixed (t : I) (x : P) : c.shrink k t (c.base k x) = c.base k x := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change (unitInterval.symm t:ℝ) * 0 = 0
  exact mul_zero _

theorem continuous_shrink :
    Continuous (fun v : I × c.space k => c.shrink k v.1 v.2) := by
  have h : Continuous (fun v : I × c.space k =>
      (unitInterval.symm v.1:ℝ) * c.height k v.2) :=
    (continuous_subtypeVal.comp (unitInterval.continuous_symm.comp continuous_fst)).mul
      ((c.continuous_height k).comp continuous_snd)
  exact (((c.continuous_project k).comp continuous_snd).prodMk
    (h.subtype_mk _)).subtype_mk _

def retract : C(c.space k,c.space k) :=
  ⟨c.base k ∘ c.project k,(c.continuous_base k).comp (c.continuous_project k)⟩

def fiberwise : (ContinuousMap.id (c.space k)).HomotopyWith (c.retract k)
    (fun f => (∀ z, c.project k (f z) = c.project k z) ∧ ∀ x, f (c.base k x) = c.base k x) where
  toFun v := c.shrink k v.1 v.2
  continuous_toFun := c.continuous_shrink k
  map_zero_left := c.shrink_zero k
  map_one_left := c.shrink_one k
  prop' t := ⟨c.shrink_project k t,c.shrink_fixed k t⟩

end HeightRule

end
end StructureCompetition.Intrinsic
