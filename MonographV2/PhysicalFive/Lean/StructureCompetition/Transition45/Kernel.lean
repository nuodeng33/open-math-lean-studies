module

public import StructureCompetition.Transition45.Jet

/-! The graph derivative is the prescribed normalized kernel vector of the original map. -/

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
variable {k : X}

theorem tangent_null (ha : AnalyticAt ℝ F (p,a,t))
    (hk : fderiv ℝ F (p,a,t) (direction P k) = 0) :
    fderiv ℝ (tangent F) ((p,t),a) ((0,1),k) = 0 := by
  have h : HasFDerivAt swap
      (((ContinuousLinearMap.fst ℝ P ℝ).comp (.fst ℝ (P × ℝ) X)).prod
        ((ContinuousLinearMap.snd ℝ (P × ℝ) X).prod
          ((ContinuousLinearMap.snd ℝ P ℝ).comp (.fst ℝ (P × ℝ) X)))) ((p,t),a) :=
    hasFDerivAt_fst.fst.prodMk (hasFDerivAt_snd.prodMk hasFDerivAt_fst.snd)
  have hF : HasFDerivAt F (fderiv ℝ F (p,a,t)) (swap ((p,t),a)) :=
    ha.hasStrictFDerivAt.hasFDerivAt
  have eq := (hF.comp _ h).fst.fderiv
  unfold tangent
  change fderiv ℝ (fun z => ((F ∘ swap) z).1) _ _ = _
  rw [eq]
  exact congrArg Prod.fst hk

theorem velocity_kernel (ha : AnalyticAt ℝ F (p,a,t))
    (hi : Regular (tangent F) ((p,t),a))
    (hk : fderiv ℝ F (p,a,t) (direction P k) = 0)
    (hv : AnalyticAt ℝ v (p,t)) (hb : Branch (tangent F) 0 (p,t) a v) :
    velocity v (p,t) = k := by
  let T := fderiv ℝ (tangent F) ((p,t),a)
  have ht : HasFDerivAt (tangent F) T ((p,t),v (p,t)) := by
    rw [hb.start]
    exact (tangent_analytic ha).hasStrictFDerivAt.hasFDerivAt
  have he := ht.comp (f := fun z => (z,v z)) (p,t) ((hasFDerivAt_id _).prodMk hv.hasStrictFDerivAt.hasFDerivAt)
  have zero := he.unique ((hasFDerivAt_const (0:Y) (p,t)).congr_of_eventuallyEq hb.solves)
  have eq : T ((0,1),velocity v (p,t)) = 0 :=
    congrArg (fun L : P × ℝ →L[ℝ] Y => L (0,1)) zero
  have hu : T ((0,1),k) = 0 := tangent_null ha hk
  have hx : T ((0,1),velocity v (p,t)) = T ((0,1),k) := eq.trans hu.symm
  have sum (b : X) : T ((0,1),b) = T ((0,1),0)+T (0,b) := by
    rw [←map_add];simp
  rw [sum,sum k] at hx
  exact ContinuousLinearMap.IsInvertible.injective hi (add_left_cancel hx)

end
end StructureCompetition.Transition45
