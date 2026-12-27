module

public import StructureCompetition.Transition45.Classify

/-! Separate the tangential equations from the last row without removing any parameters. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {p : P} {a : X} {t : ℝ} {F : P × (X × ℝ) → Y × ℝ}
    {v : P × ℝ → X} {s : Bool → P → ℝ} {w : P → ℝ}

def swap (z : (P × ℝ) × X) := (z.1.1,z.2,z.1.2)
def unswap (z : P × (X × ℝ)) := ((z.1,z.2.2),z.2.1)

def tangent (F : P × (X × ℝ) → Y × ℝ) (z : (P × ℝ) × X) := (F (swap z)).1
def liftPoint (v : P × ℝ → X) (z : P × ℝ) := (z.1,v z,z.2)
def scalar (F : P × (X × ℝ) → Y × ℝ) (v : P × ℝ → X) (z : P × ℝ) := (F (liftPoint v z)).2

omit [CompleteSpace P] [CompleteSpace X] in
theorem swap_analytic (z : (P × ℝ) × X) : AnalyticAt ℝ swap z :=
  (analyticAt_fst.comp analyticAt_fst).prod
    (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))

omit [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y] in
theorem tangent_analytic (h : AnalyticAt ℝ F (p,a,t)) :
    AnalyticAt ℝ (tangent F) ((p,t),a) :=
  analyticAt_fst.comp (h.comp_of_eq (swap_analytic ((p,t),a)) rfl)

omit [CompleteSpace P] [CompleteSpace X] in
theorem lift_analytic (h : AnalyticAt ℝ v (p,t)) :
    AnalyticAt ℝ (liftPoint v) (p,t) := analyticAt_fst.prod (h.prod analyticAt_snd)

omit [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y] in
theorem scalar_analytic (h : AnalyticAt ℝ F (p,a,t)) (hh : AnalyticAt ℝ v (p,t))
    (he : v (p,t) = a) : AnalyticAt ℝ (scalar F v) (p,t) :=
  analyticAt_snd.comp (h.comp_of_eq (lift_analytic hh)
    (by simp only [liftPoint,he]))

omit [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y] [NormedSpace ℝ P] [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem tangent_iff (hb : Branch (tangent F) 0 (p,t) a v) :
    ∀ᶠ z in 𝓝 (p,a,t), F z = 0 ↔ v (z.1,z.2.2) = z.2.1 ∧ scalar F v (z.1,z.2.2) = 0 := by
  have hs : Tendsto unswap (𝓝 (p,a,t)) (𝓝 ((p,t),a)) :=
    (continuousAt_fst.prodMk continuousAt_snd.snd).prodMk continuousAt_snd.fst
  have ht : Tendsto (fun z : P × (X × ℝ) => (z.1,z.2.2)) (𝓝 (p,a,t)) (𝓝 (p,t)) :=
    continuousAt_fst.prodMk continuousAt_snd.snd
  filter_upwards [hs.eventually hb.unique,ht.eventually hb.solves] with z uniq ok
  constructor
  · intro h
    have hv : v (z.1,z.2.2) = z.2.1 := uniq (congrArg Prod.fst h)
    refine ⟨hv,?_⟩
    rw [scalar,liftPoint,hv]
    exact congrArg Prod.snd h
  rintro ⟨eq,last⟩
  have same : liftPoint v (z.1,z.2.2) = z := by simp [liftPoint,eq]
  rw [← same]
  exact Prod.ext ok last

end
end StructureCompetition.Transition45
