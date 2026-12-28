module

public import StructureCompetition.PencilSelection.Centers

/-!
# Analytic data for a pair of marked products

PENCIL-SELECTION.md §3. Each prescription contains both
positions, the two free slope coordinates in the square solves,
and the two low corrections in original polynomial units.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


structure Prescription where
  x : ℝ
  y : ℝ
  sx : ℝ
  sy : ℝ
  d : ℝ[X]
  e : ℝ[X]

structure Fit (P : Prefix) (D : Chart) (R : ℝ) (v : Pair) (p : Prescription) : Prop where
  distinct : p.x ≠ p.y
  sep : R < |p.x-p.y|
  first : 0 < (D.fiber P p.x).p
  second : 0 < (D.fiber P p.y).p
  low1 : p.d ∈ P.D
  low2 : p.e ∈ P.D
  keeps : C v.1*p.d + C v.2*p.e = 0
  left : p.d+C p.x*p.e = (D.fiber P p.x).error P p.sx
  right : p.d+C p.y*p.e = (D.fiber P p.y).error P p.sy

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure AnalyticPlan (f : Z → Prescription) (a : Z) : Prop where
  x : ContDiffAt ℝ ω (fun z => (f z).x) a
  y : ContDiffAt ℝ ω (fun z => (f z).y) a
  sx : ContDiffAt ℝ ω (fun z => (f z).sx) a
  sy : ContDiffAt ℝ ω (fun z => (f z).sy) a
  d : AnalyticRows (fun z => (f z).d) a
  e : AnalyticRows (fun z => (f z).e) a

theorem AnalyticPlan.comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → Z} {b : X} {f : Z → Prescription}
    (h : AnalyticPlan f (u b)) (hu : ContDiffAt ℝ ω u b) : AnalyticPlan (f ∘ u) b :=
  ⟨h.x.comp b hu,h.y.comp b hu,h.sx.comp b hu,h.sy.comp b hu,
    h.d.comp hu,h.e.comp hu⟩

variable {P : Prefix} {D : Chart} {R : ℝ} {p : Prescription}

theorem Fit.scale {v : Pair} (h : Fit P D R v p) (k : ℝ) :
    Fit P D R (k • v) p := by
  refine { h with keeps := ?_ }
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul,mul_assoc,← mul_add,h.keeps,mul_zero]

theorem Fit.finite {a b : ℝ} (ha : a ≠ 0) (h : Fit P D R (1,b/a) p) :
    Fit P D R (a,b) p := by
  simpa only [Prod.smul_mk,smul_eq_mul,mul_one,mul_div_cancel₀ _ ha] using h.scale a

theorem Fit.reciprocal {a b : ℝ} (hb : b ≠ 0) (h : Fit P D R (a/b,1) p) :
    Fit P D R (a,b) p := by
  simpa only [Prod.smul_mk,smul_eq_mul,mul_one,mul_div_cancel₀ _ hb] using h.scale b

end
end StructureCompetition.PencilSelection
