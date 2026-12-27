module

public import RankCompetition.NR01.SharedDomain
public import RankCompetition.NR01.SwitchRadius
public import RankCompetition.NR01.OddPolygon

/-!
The two bounded dictionaries for the slack columns supply exact data for every word order. The stable core has dense output for the original nonnegative matrix pairs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition StructureCompetition.SemiGeometry StructureCompetition.RealProjection Set Topology
open scoped Classical

namespace RankCompetition.NR01.Shared

variable {n j r : ℕ}

theorem nonzero (hn : 3 ≤ n) (l : Fin n) : columns (slack n) l ≠ 0 := by
  let _ : NeZero n := ⟨by omega⟩
  intro e
  have hz : Odd.Gon.column l = 0 := by
    funext i
    rw [Odd.Gon.column,← Odd.Gon.rev_entry]
    exact congrFun e i.rev
  have hh := Odd.Gon.mass_column hn l
  rw [hz,map_zero] at hh
  exact zero_ne_one hh

theorem restricted (D : Dict n r) (a : Slot n j → Coef r) (g : Slot n j → Prop)
    [DecidablePred g] :
    uses (fun l => if g l then readout D (a l) else 0) r := by
  refine ⟨fun i k => (D i k).val,fun k l => if g l then (a l k).val else 0,
    fun i k => (D i k).property.1,?_,?_⟩
  · intro k l
    change 0 ≤ if g l then (a l k).val else 0
    split
    · exact (a l k).property.1
    exact le_rfl
  intro i l
  by_cases h : g l <;> simp [h,readout]

theorem reachable (hn : 3 ≤ n) (ha : menuValue (slack n) r 2 = 0) :
    tests (slack n) j ⊆ range (emit n j r) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨D,σ,a,he⟩ := outputs_mem.mp ((menuValue_zero_iff _ r (by decide : 1 ≤ 2)).mp ha)
  rintro _ ⟨π,rfl⟩
  let i (l : Slot n j) := (π l).2
  let x (b : Fin 2) (l : Slot n j) := if σ (i l) = b then readout (D b) (a (i l)) else 0
  have hx (b : Fin 2) (l : Slot n j) : x b l =
      if σ (i l) = b then columns (slack n) (i l) else 0 := by
    unfold x
    split
    · rename_i h
      rw [← h,he]
    rfl
  have hu (b : Fin 2) : uses (x b) r :=
    restricted _ (fun l => a (i l)) (fun l => σ (i l) = b)
  have hcases (l : Slot n j) : σ (i l) = 0 ∨ σ (i l) = 1 := by omega
  have hs : (x 0,x 1) ∈ source n j r := by
    refine ⟨hu _,hu _,fun l => ?_⟩
    change (x 0 l ≠ 0 ∧ x 1 l = 0) ∨ (x 0 l = 0 ∧ x 1 l ≠ 0)
    rcases hcases l with h|h <;> simp [hx,h,nonzero hn]
  refine ⟨⟨_,hs⟩,?_⟩
  funext l
  change x 0 l + x 1 l = columns (slack n) (i l)
  rcases hcases l with h|h <;> simp [hx,h]

theorem has_component (hn : 3 ≤ n) (ha : menuValue (slack n) r 2 = 0) (j : ℕ) :
    Nonempty (ConnectedComponents (stableCore (emit n j r))) := by
  have he : Nonempty (source n j r) := by
    obtain ⟨x,_⟩ := reachable (j:=j) hn ha (mem_range_self (Equiv.refl _))
    exact ⟨x⟩
  exact stable_nonempty Topology.IsEmbedding.subtypeVal (cont n j r) (diagram n j r)

end RankCompetition.NR01.Shared
