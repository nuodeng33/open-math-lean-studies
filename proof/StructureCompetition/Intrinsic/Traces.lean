module

public import StructureCompetition.Intrinsic.AllNorms
public import StructureCompetition.Intrinsic.BalancedChart

/-! Continuous maps with semialgebraic graphs, homotopies and two-sided homotopy inverses. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Geometric
open RealProjection SemiGeometry
variable {X Y Z E F G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {e : X → E} {a : Y → F} {b : Z → G}

def clock (e : X → E) (z : I × X) := ((z.1:ℝ),e z.2)

structure Trace (e : X → E) (a : Y → F) (g : X → Y) : Prop where
  cont : Continuous g
  graph : Semi (fun z : E × F => ∃ x, e x = z.1 ∧ a (g x) = z.2)

def Motion (e : X → E) (a : Y → F) (f g : X → Y) :=
  ∃ H : I × X → Y, Trace (clock e) a H ∧ (∀ x, H (0,x) = f x) ∧ ∀ x, H (1,x) = g x

def Equivalence (e : X → E) (a : Y → F) (q : X → Y) :=
  Trace e a q ∧ ∃ g : Y → X, Trace a e g ∧
    Motion e e id (g ∘ q) ∧ Motion a a id (q ∘ g)

theorem Trace.of_relation {g : X → Y} (hc : Continuous g)
    (he : Semi (fun z => z ∈ range e)) {p : E × F → Prop} (hp : Semi p)
    (eq : ∀ x y, p (e x,y) ↔ a (g x) = y) : Trace e a g := by
  refine ⟨hc,((he.preimage PMap.fst).and hp).congr ?_⟩
  rintro ⟨z,w⟩
  change z ∈ range e ∧ p (z,w) ↔ ∃ x, e x = z ∧ a (g x) = w
  constructor
  · rintro ⟨⟨x,rfl⟩,h⟩
    exact ⟨x,rfl,(eq x w).mp h⟩
  rintro ⟨x,rfl,h⟩
  exact ⟨mem_range_self _,(eq _ _).mpr h⟩

theorem Trace.of_poly [FiniteDimensional ℝ F] {g : X → Y} (hc : Continuous g)
    (he : Semi (fun z => z ∈ range e)) {p : E → F} (hp : PMap p)
    (eq : ∀ x, p (e x) = a (g x)) : Trace e a g :=
  Trace.of_relation hc he (semi_eq (hp.comp PMap.fst) PMap.snd)
    (fun x _ => by dsimp;rw [eq])

omit [TopologicalSpace X] in
lemma semi_clock (he : Semi (fun z => z ∈ range e)) :
    Semi (fun z => z ∈ range (clock e)) := by
  have ht : IsPoly (fun z : ℝ × E => z.1) := PMap.fst.scalar
  refine ((((IsPoly.const 0).le ht).and (ht.le (IsPoly.const 1))).and
    (he.preimage PMap.snd)).congr ?_
  exact fun _ => ⟨fun ⟨ht,⟨x,hx⟩⟩ => ⟨(⟨_,ht⟩,x),Prod.ext rfl hx⟩,
    fun ⟨⟨t,x⟩,h⟩ => by rw [← h];exact ⟨t.property,mem_range_self _⟩⟩

end Geometric

end
end StructureCompetition.Intrinsic
