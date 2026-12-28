module

public import StructureCompetition.PencilSelection.Partners

/-!
# Exact analytic selections with actual operands

PENCIL-SELECTION.md §3. A selection lists all four inputs,
both errors and both positions in unshifted coordinates.
No continuity of a choice of representatives is postulated.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


structure Selection where
  x : ℝ
  y : ℝ
  d : ℝ[X]
  e : ℝ[X]
  p : Partners
  q : Partners

def Prescription.realize (p : Prescription) (P : Prefix) (D : Chart)
    (c : ℝ → ℝ[X]) : Selection :=
  ⟨p.x,p.y,p.d,p.e,(D.fiber P p.x).partners P (c p.x) p.sx,
    (D.fiber P p.y).partners P (c p.y) p.sy⟩

structure SelectsAt (P : Prefix) (F G : ℝ[X]) (R : ℝ) (v : Pair) (s : Selection) : Prop where
  distinct : s.x ≠ s.y
  sep : R < |s.x-s.y|
  low1 : s.d ∈ P.D
  low2 : s.e ∈ P.D
  keeps : C v.1*s.d+C v.2*s.e = 0
  first : IsMark P (F+s.d) (G+s.e) s.x s.p
  second : IsMark P (F+s.d) (G+s.e) s.y s.q

variable {P : Prefix} {F G : ℝ[X]} {D : Chart} {R : ℝ} {v : Pair} {c : ℝ → ℝ[X]}
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure AnalyticSelection (f : Z → Selection) (a : Z) : Prop where
  x : ContDiffAt ℝ ω (fun z => (f z).x) a
  y : ContDiffAt ℝ ω (fun z => (f z).y) a
  d : AnalyticRows (fun z => (f z).d) a
  e : AnalyticRows (fun z => (f z).e) a
  p : AnalyticPartners (fun z => (f z).p) a
  q : AnalyticPartners (fun z => (f z).q) a

theorem Fit.realize {p : Prescription} (h : Fit P D R v p) (hh : P.h ≠ 0)
    (hc : ∀ t, IsCenter P F G D t (c t)) : SelectsAt P F G R v (p.realize P D c) :=
  ⟨h.distinct,h.sep,h.low1,h.low2,h.keeps,
    (hc _).realize hh h.first h.left,(hc _).realize hh h.second h.right⟩

theorem AnalyticPlan.realize {a : Z} {f : Z → Prescription} (h : AnalyticPlan f a)
    (hc : ∀ t, AnalyticRows c t) (hf : Fit P D R v (f a)) :
    AnalyticSelection (fun z => (f z).realize P D c) a :=
  ⟨h.x,h.y,h.d,h.e,
   (analytic_fiber D P h.x).partners P hf.first h.sx ((hc _).comp h.x),
   (analytic_fiber D P h.y).partners P hf.second h.sy ((hc _).comp h.y)⟩

theorem local_selections {a b : ℝ} (hh : P.h ≠ 0)
    (ha : GoodRoot D P a) (hb : GoodRoot D P b) (hne : a ≠ b)
    (hi : GoodInfinity D P) (hr : Realizes P F G D) (R : ℝ) :
    (∀ τ, ∃ f : ℝ → Selection,
      ∀ᶠ t in 𝓝 τ, SelectsAt P F G R (1,t) (f t) ∧ AnalyticSelection f t) ∧
    (∃ g : ℝ → Selection,
      ∀ᶠ s in 𝓝 (0:ℝ), SelectsAt P F G R (s,1) (g s) ∧ AnalyticSelection g s) := by
  obtain ⟨c,hc,hca⟩ := hr.analytic_centers
  have realize {u : ℝ → Pair} {τ : ℝ}
      (he : ∃ f : ℝ → Prescription, ∀ᶠ t in 𝓝 τ, Fit P D R (u t) (f t) ∧ AnalyticPlan f t) :
      ∃ g : ℝ → Selection, ∀ᶠ t in 𝓝 τ, SelectsAt P F G R (u t) (g t) ∧ AnalyticSelection g t := by
    obtain ⟨f,hf⟩ := he
    refine ⟨fun t => (f t).realize P D c,?_⟩
    filter_upwards [hf] with t ht
    exact ⟨ht.1.realize hh hc,ht.2.realize hca ht.1⟩
  refine ⟨fun τ => realize (u := fun t => (1,t)) ?_,
    realize (u := fun s => (s,1)) (hi.local_plan hh R)⟩
  by_cases hd : a = τ
  · exact hb.local_plan hh (sub_ne_zero.mpr (hne.symm.trans_eq hd)) R
  exact ha.local_plan hh (sub_ne_zero.mpr hd) R

end
end StructureCompetition.PencilSelection
