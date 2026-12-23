module

public import StructureCompetition.Transition45.Kernel

/-! A check on the original 38 plus one equations, before inversion or restriction to a critical graph. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {p : P} {a : X} {t : ℝ} {F : P × (X × ℝ) → Y × ℝ}
    {v : P × ℝ → X} {s : Bool → P → ℝ} {w : P → ℝ}
variable {H : P × (X × ℝ) → ℝ}
variable {k : X} {L : Y →L[ℝ] ℝ}

def normal (L : Y →L[ℝ] ℝ) : Y × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ Y ℝ) - L.comp (ContinuousLinearMap.fst ℝ Y ℝ)

def measured (F : P × (X × ℝ) → Y × ℝ) (L : Y →L[ℝ] ℝ) := normal L ∘ F

structure FoldTest (F : P × (X × ℝ) → Y × ℝ) (p : P) (a : X) (t : ℝ) (k : X)
    (L : Y →L[ℝ] ℝ) : Prop where
  analytic : AnalyticAt ℝ F (p,a,t)
  zero : F (p,a,t) = 0
  minor : Regular (tangent F) ((p,t),a)
  kernel : fderiv ℝ F (p,a,t) (direction P k) = 0
  left : ∀ y : X × ℝ, fderiv ℝ (measured F L) (p,a,t) (0,y) = 0
  cross : fderiv ℝ (fderiv ℝ (measured F L)) (p,a,t) (direction P k) (direction P k) ≠ 0

theorem FoldTest.measure (h : FoldTest F p a t k L) : AnalyticAt ℝ (measured F L) (p,a,t) :=
  ((normal L).analyticAt _).comp h.analytic

theorem FoldTest.solve [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y]
    (h : FoldTest F p a t k L) :
    ∃ v, AnalyticAt ℝ v (p,t) ∧ Branch (tangent F) 0 (p,t) a v :=
  analytic_branch (tangent_analytic h.analytic) h.minor (congrArg Prod.fst h.zero)

omit [NormedSpace ℝ X] [NormedSpace ℝ P] in
theorem reduction_eq (hb : Branch (tangent F) 0 (p,t) a v) :
    scalar F v =ᶠ[𝓝 (p,t)] measured F L ∘ liftPoint v := by
  filter_upwards [hb.solves] with z h
  change (F (liftPoint v z)).2 = (F (liftPoint v z)).2 - L (F (liftPoint v z)).1
  change (F (liftPoint v z)).1 = 0 at h
  rw [h,map_zero,sub_zero]

end
end StructureCompetition.Transition45
