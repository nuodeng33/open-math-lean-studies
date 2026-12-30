import LiftArbitrary
import StructureCompetition.StableCore.CoreEquivalence

namespace SharedLift
open Metric StructureCompetition
open scoped RealInnerProductSpace
noncomputable section
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]

abbrev Part (f : P → E) := ConnectedComponents (robustLocus f)
abbrev Occurrence (f : P → E) := robustLocus f × ℕ

def physical (f : P → E) (G : Finset (Occurrence f) → Prop) :
    Family (Part f) (Occurrence f) E :=
  ⟨fun c => f '' componentSet f c, fun p => ConnectedComponents.mk p.1,
    fun p => f p.1.val, G⟩

omit [InnerProductSpace ℝ E] in
theorem physicalRound {f : P → E} (hf : ∀ p, f p ∈ sphere (0:E) 1)
    (G : Finset (Occurrence f) → Prop) : Round (physical f G) := by
  refine ⟨fun i => (componentSet_nonempty f i).image _,?_,?_⟩
  · rintro i _ ⟨p,_,rfl⟩
    exact hf p
  · intro p
    exact ⟨p.1.val,⟨p.1.property,rfl⟩,rfl⟩

omit [InnerProductSpace ℝ E] in
theorem freeCopies (f : P → E) : Fresh (physical f (fun _ => True)) := by
  classical
  intro A _ c x hx ε he
  obtain ⟨p,⟨hp,eq⟩,rfl⟩ := hx
  let y : Occurrence f := (⟨p,hp⟩,A.sup Prod.snd + 1)
  have hn : y ∉ A := by
    intro hy
    exact (Nat.not_succ_le_self _) (Finset.le_sup (f := Prod.snd) hy)
  exact ⟨y,hn,eq,by change dist (f p) (f p) < ε; simpa,insert y A,trivial,
    Finset.coe_insert _ _⟩

end
end SharedLift
