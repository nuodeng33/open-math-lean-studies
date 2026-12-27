import Centers481
import Select481

namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V]

variable (r : Mark481 V)

def Generic481 (P : Plane) : Prop :=
  P.val ∉ actualFrontierUnion ∧ ∃ p : E32, 0 < p (Fin.last 32) ∧
    AlgebraicIndependent ℚ p ∧ matVec33 P.val p = p

theorem chosen_point481 (x : Plane) (hx : x ∉ drop481) :
    ∃ c : Plane, c ∉ drop481 ∧ footprint481 r c = footprint481 r x ∧
      ((footprint481 r c).card = 26 → Generic481 c) := by
  by_cases top : (footprint481 r x).card = 26
  swap
  · exact ⟨x,hx,rfl,fun e => (top e).elim⟩
  have hm : cell481 r (footprint481 r x) ⊆ OmegaUnion :=
    cell_side481 r (bary_body481 r x)
  have hd : 25 ≤ dimension (cell481 r (footprint481 r x)) :=
    dimension_cell481 r (bary_spec481 r x).1 rfl top
  obtain ⟨P,p,hP,n,t,i,u⟩ := select_generic481 (semi_cell481 r _) hm hd
  let c : Plane := ⟨P,hm hP⟩
  obtain ⟨v,hv,eq,f⟩ := (mem_cell481 r _ _).mp hP
  have vs : v = bary481 r c :=
    r.inj hv (bary_spec481 r c).1 (eq.trans (bary_spec481 r c).2.symm)
  have e : footprint481 r c = footprint481 r x := (congrArg face481 vs).symm.trans f
  exact ⟨c,fun d => hx (small_drops481 r d (le_of_eq e.symm)),e,fun _ => ⟨n,p,t,i,u⟩⟩

theorem centers_exist481 (k : ℕ) :
    ∃ T : Set Plane, Centers481 r k T ∧ (k = 25 → ∀ c ∈ T, Generic481 c) := by
  let I := {s : Finset V // ∃ x : Plane, x ∉ drop481 ∧ footprint481 r x = s ∧ s.card=k+1}
  have select (s : I) : ∃ c : Plane, c ∉ drop481 ∧ footprint481 r c = s.val ∧
      s.val.card = k+1 ∧ (k=25 → Generic481 c) := by
    obtain ⟨x,hx,f,h⟩ := s.property
    obtain ⟨c,d,e,u⟩ := chosen_point481 r x hx
    exact ⟨c,d,e.trans f,h,fun hk => u (by rw [e,f,h,hk])⟩
  choose g hg using select
  refine ⟨range g,⟨?_,?_,?_⟩,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact ⟨(hg s).1,by rw [(hg s).2.1,(hg s).2.2.1]⟩
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ he
    exact congrArg g (Subtype.ext (((hg s).2.1.symm.trans he).trans (hg t).2.1))
  · intro x d h
    let s : I := ⟨footprint481 r x,x,d,rfl,h⟩
    exact ⟨g s,⟨s,rfl⟩,(hg s).2.1⟩
  rintro e _ ⟨s,rfl⟩
  exact (hg s).2.2.2 e

#print axioms chosen_point481
#print axioms centers_exist481
end
end MultiplicationBudget.DropUnion.Twisted481
