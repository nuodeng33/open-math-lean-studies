module

public import StructureCompetition.Intrinsic.Height
public import StructureCompetition.SemiGeometry.Parameters

/-! Continuous semialgebraic real functions, represented by their exact graphs. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Scalar (f : E → ℝ) : Prop where
  cont : Continuous f
  graph : Semi (fun z : E × ℝ => z.2 = f z.1)

namespace Scalar

variable {f g : E → ℝ}

theorem polynomial [FiniteDimensional ℝ E] (h : IsPoly f) : Scalar f :=
  ⟨poly_continuous h,PMap.snd.scalar.eq (h.comp PMap.fst)⟩

theorem constant (a : ℝ) : Scalar (fun _ : E => a) :=
  ⟨continuous_const,PMap.snd.scalar.eq (IsPoly.const a)⟩

theorem merge (hf : Scalar f) (hg : Scalar g)
    {q : ℝ → ℝ → ℝ} (hc : Continuous (fun t : ℝ × ℝ => q t.1 t.2))
    (hq : Semi (fun z : ℝ × ℝ × ℝ => z.1 = q z.2.1 z.2.2)) :
    Scalar (fun x => q (f x) (g x)) := by
  refine ⟨hc.comp (hf.cont.prodMk hg.cont),?_⟩
  let W := (E × ℝ) × ℝ × ℝ
  have hx : PMap (fun z : W => z.1.1) := PMap.fst.comp PMap.fst
  have ha : PMap (fun z : W => z.2.1) := PMap.fst.comp PMap.snd
  have hb : PMap (fun z : W => z.2.2) := PMap.snd.comp PMap.snd
  have hy : PMap (fun z : W => (z.1.2,z.2)) := (PMap.snd.comp PMap.fst).prod PMap.snd
  refine ((hf.graph.preimage (hx.prod ha)).and
    ((hg.graph.preimage (hx.prod hb)).and (hq.preimage hy))).exists_vector.congr ?_
  rintro ⟨x,t⟩
  change (∃ v : ℝ × ℝ, v.1 = f x ∧ v.2 = g x ∧ t = q v.1 v.2) ↔ t = q (f x) (g x)
  constructor
  · rintro ⟨⟨a,b⟩,h₁,h₂,h₃⟩
    exact h₃.trans (congrArg₂ q h₁ h₂)
  exact fun h => ⟨(f x,g x),rfl,rfl,h⟩

lemma combine_poly (hf : Scalar f) (hg : Scalar g)
    {q : ℝ → ℝ → ℝ} (hp : IsPoly (fun t : ℝ × ℝ => q t.1 t.2)) :
    Scalar (fun x => q (f x) (g x)) :=
  hf.merge hg (poly_continuous hp) (PMap.fst.scalar.eq (hp.comp PMap.snd))

theorem add (hf : Scalar f) (hg : Scalar g) : Scalar (fun x => f x + g x) :=
  hf.combine_poly (q := (· + ·)) hg (PMap.fst.scalar.add PMap.snd.scalar)

theorem mul (hf : Scalar f) (hg : Scalar g) : Scalar (fun x => f x * g x) :=
  hf.combine_poly (q := (· * ·)) hg (PMap.fst.scalar.mul PMap.snd.scalar)

theorem sub (hf : Scalar f) (hg : Scalar g) : Scalar (fun x => f x - g x) :=
  hf.combine_poly (q := (· - ·)) hg (PMap.fst.scalar.sub PMap.snd.scalar)

end Scalar

end
end StructureCompetition.Intrinsic
