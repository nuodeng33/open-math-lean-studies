module

public import StructureCompetition.Intrinsic.VertexGuards

/-! Global continuous semialgebraic extension of the vertex inequalities. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Marked
open RealProjection SemiGeometry Metric
open scoped Classical
variable {V : Type} [Fintype V] [PartialOrder V]
  {x y : V → ℝ} {K : Set (V → ℝ)} {D : Set V}

structure Guard {V : Type} [Fintype V] (K : Set (V → ℝ)) where
  val : (V → ℝ) → ℝ
  scalar : Scalar val
  interval : ∀ x, val x ∈ Icc 0 1
  zero : ∀ x, val x = 0 ↔ x ∈ K

omit [PartialOrder V] in
lemma has_guard (hc : IsClosed K) (hs : Semi (fun x => x ∈ K)) :
    Nonempty (Guard K) := by
  obtain ⟨g,hg,h⟩ := closed_guard hc hs
  exact ⟨⟨g,hg,fun x => (h x).1,fun x => (h x).2⟩⟩

abbrev Label {V : Type} (D : Set V) := Option {i // i ∉ D}

def offset (D : Set V) : Label D → (V → ℝ) → ℝ
  | none => fun _ => 0
  | some i => above i.val

def gate (g : Guard K) (D : Set V) : Label D → (V → ℝ) → ℝ
  | none => g.val
  | some i => fun x => trim (x i.val)

lemma offset_scalar (D : Set V) (i : Label D) : Scalar (offset D i) := by
  cases i with
  | none => exact Scalar.constant _
  | some j => exact above_scalar _

omit [PartialOrder V] in
lemma gate_scalar (g : Guard K) (D : Set V) (i : Label D) : Scalar (gate g D i) := by
  cases i with
  | none => exact g.scalar
  | some j => exact trim_scalar _

def rule (g : Guard K) (D : Set V) : HeightRule (V → ℝ) (Label D) where
  r := offset D
  h := gate g D
  cr i := (offset_scalar D i).cont
  ch i := (gate_scalar g D i).cont
  nr i z := by
    cases i with
    | none => exact le_rfl
    | some j => exact Finset.sum_nonneg fun _ _ => le_min zero_le_one (le_max_left _ _)
  nh i z := by
    cases i with
    | none => exact (g.interval z).1
    | some j => exact le_min zero_le_one (le_max_left _ _)
  cap i z := by
    cases i with
    | none => exact (g.interval z).2
    | some j => exact min_le_left _ _

lemma rule_definable (g : Guard K) (D : Set V) : Definable (rule g D) :=
  ⟨offset_scalar D,gate_scalar g D⟩

end Marked

end
end StructureCompetition.Intrinsic
