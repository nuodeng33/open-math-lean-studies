import Ch6Upper.SevenFlagSamePath

/-! Parameterization by discrete histories. Edges are stored with the newest first.
The enumeration includes even those branches pruned by the budget test. -/
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

def replayEdges : List Edge → State
  | [] => start
  | (a,b,z) :: es => addEdge (replayEdges es) a b z

theorem replayEdges_path (es : List Edge) :
    (replayEdges es).path = es.reverse := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b,z⟩
    simp only [replayEdges, addEdge, ih, List.reverse_cons]

def allEdges : ℕ → Finset (List Edge)
  | 0 => {[]}
  | n+1 => (allEdges n).biUnion fun es =>
    let D := (replayEdges es).old
    D.biUnion fun a => D.biUnion fun b =>
      (Finset.range (a+b+1)).image fun z => (a,b,z) :: es

variable {K : Type} [Field K]

def Follows : List Edge → Space K → Prop
  | [], V => V = inputs K
  | (a,b,z) :: es, V =>
      ∃ (W : Space K) (f g v u : K[X]), Follows es W ∧
        NormalizedStep W (replayEdges es).old f g v u ∧
        f.natDegree = a ∧ g.natDegree = b ∧ (f*g-v).natDegree = z ∧
        V = adjoin W (f*g)

theorem ActualTrail.enumerated {V : Space K} {s : State} (tr : ActualTrail V s) :
    ∃ es, Follows es V ∧ replayEdges es = s ∧ es ∈ allEdges s.path.length := by
  induction tr with
  | start => exact ⟨[], rfl, rfl, Finset.mem_singleton_self _⟩
  | @step W prev f g v u old data ih =>
    obtain ⟨es, he, rfl, hm⟩ := ih
    have hf := old.pivots.mem data.left.mem data.left.normal.ne_zero
    have hg := old.pivots.mem data.right.mem data.right.normal.ne_zero
    have hz : (f*g-v).natDegree ≤ f.natDegree + g.natDegree := data.le.trans natDegree_mul_le
    refine ⟨(f.natDegree,g.natDegree,(f*g-v).natDegree) :: es, ?_, rfl, ?_⟩
    · exact ⟨W, f, g, v, u, he, data, rfl, rfl, rfl, rfl⟩
    · simp only [addEdge, List.length_append, List.length_singleton, allEdges]
      refine Finset.mem_biUnion.mpr ⟨es, hm, Finset.mem_biUnion.mpr ⟨_, hf, ?_⟩⟩
      exact Finset.mem_biUnion.mpr ⟨_, hg, Finset.mem_image.mpr
        ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hz), rfl⟩⟩

theorem Follows.actual {V : Space K} {es : List Edge} (h : Follows es V) :
    ActualTrail V (replayEdges es) := by
  induction es generalizing V with
  | nil =>
    rw [Follows] at h
    rw [h]
    exact ActualTrail.start
  | cons e es ih =>
    rcases e with ⟨a,b,z⟩
    rw [Follows] at h
    obtain ⟨W, f, g, v, u, hw, data, rfl, rfl, rfl, rfl⟩ := h
    exact (ih hw).step data

#print axioms ActualTrail.enumerated
#print axioms Follows.actual
end
end MF25.SevenFlag
