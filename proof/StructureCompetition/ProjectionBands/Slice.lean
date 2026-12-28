module

public import StructureCompetition.SemiGeometry.Parameters

/-! Continuous scalar sections with semialgebraic comparisons. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Polynomial RealProjection SemiGeometry Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure Slice (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val : E → ℝ
  continuous : Continuous val
  lower : Semi (fun z : E × ℝ => val z.1 ≤ z.2)
  upper : Semi (fun z : E × ℝ => z.2 ≤ val z.1)

namespace Slice

def poly {f : E → ℝ} (hf : IsPoly f) : Slice E where
  val := f
  continuous := poly_continuous hf
  lower := (hf.comp PMap.fst).le PMap.snd.scalar
  upper := PMap.snd.scalar.le (hf.comp PMap.fst)

def top (a b : Slice E) : Slice E where
  val x := max (a.val x) (b.val x)
  continuous := a.continuous.max b.continuous
  lower := (a.lower.and b.lower).congr fun _ => max_le_iff.symm
  upper := (a.upper.or b.upper).congr fun _ => le_max_iff.symm

def base (a b : Slice E) : Slice E where
  val x := min (a.val x) (b.val x)
  continuous := a.continuous.min b.continuous
  lower := (a.lower.or b.lower).congr fun _ => min_le_iff.symm
  upper := (a.upper.and b.upper).congr fun _ => le_min_iff.symm

def clip (a b t : Slice E) := a.top (b.base t)

omit [FiniteDimensional ℝ E] in
theorem graph (a : Slice E) : Semi (fun z : E × ℝ => a.val z.1 = z.2) :=
  (a.lower.and a.upper).congr fun _ => le_antisymm_iff.symm

def ofGraph (f : E → ℝ) (hf : Continuous f) (hs : Semi (fun z : E × ℝ => f z.1 = z.2)) :
    Slice E := by
  have hx : PMap (fun z : (E × ℝ) × ℝ => z.1.1) := PMap.fst.comp PMap.fst
  have ht : IsPoly (fun z : (E × ℝ) × ℝ => z.1.2) := (PMap.snd.comp PMap.fst).scalar
  have hy : IsPoly (fun z : (E × ℝ) × ℝ => z.2) := PMap.snd.scalar
  refine ⟨f,hf,?_,?_⟩
  · have h : Semi (fun z : (E × ℝ) × ℝ => f z.1.1 = z.2 ∧ z.2 ≤ z.1.2) :=
      (hs.preimage (hx.prod hy.as_map)).and
        (hy.le ht)
    exact h.exists_real.congr fun _ => by simp
  · have h : Semi (fun z : (E × ℝ) × ℝ => f z.1.1 = z.2 ∧ z.1.2 ≤ z.2) :=
      (hs.preimage (hx.prod hy.as_map)).and
        (ht.le hy)
    exact h.exists_real.congr fun _ => by simp

end Slice

end
end StructureCompetition.ProjectionBands
