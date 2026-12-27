import Choice481

/-! Every top cell carries an ordinary incident point realized by jointly
independent gate and readout coordinates in an actual history. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V]

theorem fixed_input481 {P : Plane} (g : Generic481 P) :
    ∃ (s : Rank32.Shape) (w : Point33), AlgebraicIndependent ℚ w ∧
      normProj25 s (normGatePart33 w) = P.val ∧
      0 < normIncidence33 s w (Fin.last 32) ∧ AlgebraicIndependent ℚ (normIncidence33 s w) ∧
      matVec33 P.val (normIncidence33 s w) = normIncidence33 s w := by
  obtain ⟨h,p,hp,i,e⟩ := g
  have shape : ∃ s, P.val ∈ actualSpacesOfShape s := by
    rcases P.property with (a|b)|c
    · exact ⟨.square16,show P.val ∈ ActualSpacesA from
        Classical.byContradiction fun u => h (Or.inl (Or.inl ⟨a,u⟩))⟩
    · exact ⟨.product20,show P.val ∈ ActualSpacesB from
        Classical.byContradiction fun u => h (Or.inl (Or.inr ⟨b,u⟩))⟩
    exact ⟨.product24,show P.val ∈ ActualSpacesC from
      Classical.byContradiction fun u => h (Or.inr ⟨c,u⟩)⟩
  obtain ⟨s,hs⟩ := shape
  obtain ⟨w,ind,out,plane⟩ := actual_fixed_projector_independent_lift s i hs e
  have r : normIncidence33 s w=p := by rw [normIncidence33_eq];exact out
  refine ⟨s,w,ind,plane,?_⟩
  rw [r]
  exact ⟨hp,i,e⟩

theorem all_top_cells481 (r : Mark481 V)
    (x : V → ℝ) (hx : x ∈ body481 r false) (top : (face481 x).card=26) :
    ∃ (P : Plane) (s : Rank32.Shape) (w : Point33),
      footprint481 r P = face481 x ∧ P.val ∉ actualFrontierUnion ∧
      AlgebraicIndependent ℚ w ∧ normProj25 s (normGatePart33 w) = P.val ∧
      0 < normIncidence33 s w (Fin.last 32) ∧ AlgebraicIndependent ℚ (normIncidence33 s w) ∧
      matVec33 P.val (normIncidence33 s w) = normIncidence33 s w := by
  have sub : cell481 r (face481 x) ⊆ OmegaUnion := cell_side481 r hx
  have dim : 25 ≤ dimension (cell481 r (face481 x)) := dimension_cell481 r hx.1 rfl top
  obtain ⟨Q,p,m,n,t,u,b⟩ := select_generic481 (semi_cell481 r _) sub dim
  let P : Plane := ⟨Q,sub m⟩
  have g : Generic481 P := ⟨n,p,t,u,b⟩
  obtain ⟨z,hz,eq,f⟩ := (mem_cell481 r _ _).mp m
  have e : bary481 r P=z := r.inj (bary_spec481 r P).1 hz ((bary_spec481 r P).2.trans eq.symm)
  obtain ⟨s,w,j⟩ := fixed_input481 g
  exact ⟨P,s,w,(congrArg face481 e).trans f,g.1,j⟩

#print axioms fixed_input481
#print axioms all_top_cells481
end
end MultiplicationBudget.DropUnion.Twisted481
