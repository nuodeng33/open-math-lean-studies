module

public import StructureCompetition.SevenMarks.FullPairs

/-! SEVEN-MARK-BOUND-CHECK. Changing the order of equal-degree arms conjugates the ordered chart by a linear involution. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def reorder (a : Bool) (x : Point) : Point := if a then (x.1,-x.2) else x

def rechart (a b : Bool) : Source →ₗ[ℝ] Source where
  toFun z := (z.1,reorder a z.2.1,reorder b z.2.2)
  map_add' z u := by
    cases a <;> cases b
    · rfl
    all_goals simp [reorder,add_comm]
  map_smul' c z := by
    cases a <;> cases b
    · rfl
    all_goals simp [reorder,smul_neg]

theorem reorder_twice (a : Bool) (x : Point) : reorder a (reorder a x) = x := by
  cases a <;> simp [reorder]

theorem rechart_injective (a b : Bool) : Function.Injective (rechart a b) := by
  have inv : Function.LeftInverse (rechart a b) (rechart a b) := by
    intro t
    exact Prod.ext rfl (Prod.ext (reorder_twice _ _) (reorder_twice _ _))
  exact inv.injective

theorem reordered_square (a : Bool) (s : Axes) (x : Point) :
    Q s (readQuad (reorder a x).2) = Q s (readQuad x.2) := by
  cases a
  · rfl
  exact flip_square s (readQuad x.2)

theorem reordered_incidence (a b : Bool) (s : Axes) (W : Quad) (x : Point) :
    incidence s W b (reorder (a && !b) x) = incidence s W b x := by
  cases b
  · have eq : (reorder a x).1 = x.1 := by cases a <;> rfl
    simp only [incidence,Bool.not_false,Bool.and_true,Bool.false_eq_true,↓reduceIte,
      reordered_square,eq]
  simp [reorder]

theorem reorder_weight (a : Bool) (x : Point) : (reorder a x).1 = x.1 := by
  cases a <;> rfl

theorem rechart_program (d : Data) (b c a e : Bool) :
    d.programMap b c ∘ (rechart (a && !b) (e && !c)) = d.programMap b c := by
  funext u
  simp only [Function.comp_def,Data.programMap,Data.evaluateChart,rechart,LinearMap.coe_mk,
    AddHom.coe_mk,solveLevels,reordered_incidence,interpolate,separation,leftWeight,rightWeight,
    reorder_weight]

end
end StructureCompetition.SevenMarks
