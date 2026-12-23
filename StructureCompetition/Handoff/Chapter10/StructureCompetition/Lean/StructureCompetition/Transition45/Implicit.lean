module

public import StructureCompetition.Transition45.Inverse

/-! Analytic dependence of the isolated root on all parameters and stability of the Jacobian in the unknowns. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {p : P} {a : X} {f : P × X → Y} {y : Y}

def Regular (f : P × X → Y) (z : P × X) :=
  (fderiv ℝ f z ∘L .inr ℝ P X).IsInvertible

omit [CompleteSpace P] in
theorem Regular.near {z : P × X} (hi : Regular f z) (ha : AnalyticAt ℝ f z) :
    ∀ᶠ w in 𝓝 z, Regular f w := by
  unfold Regular at *
  apply Tendsto.eventually _ hi.eventually_nhds
  exact (ha.fderiv.continuousAt.clm_comp continuousAt_const).tendsto

theorem analytic_branch (ha : AnalyticAt ℝ f (p,a)) (hi : Regular f (p,a))
    (he : f (p,a) = y) :
    ∃ u : P → X, AnalyticAt ℝ u p ∧ Branch f y p a u := by
  subst y
  let φ := ha.hasStrictFDerivAt.implicitFunctionDataOfProdDomain hi
  let g := φ.toOpenPartialHomeomorph
  have e : φ.pt = (p,a) := by exact ha.hasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain hi
  have l : φ.leftFun = f := by exact ha.hasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain hi
  have r : φ.rightFun = Prod.fst := by
    exact ha.hasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain hi
  have eg (z : P × X) : g z = (f z,z.1) := by
    rw [show g=φ.toOpenPartialHomeomorph from rfl,φ.toOpenPartialHomeomorph_apply,l,r]
  have src : (p,a) ∈ g.source := e ▸ φ.pt_mem_toOpenPartialHomeomorph_source
  have inv := implicit_analytic φ (by rw [l,e];exact ha) (by rw [r,e];exact analyticAt_fst)
  rw [l,r,e] at inv
  let t := fun q : P => (f (p,a),q)
  let u := fun q => (g.symm (t q)).2
  have ht : AnalyticAt ℝ t p := analyticAt_const.prod analyticAt_id
  have hu : AnalyticAt ℝ u p := analyticAt_snd.comp (inv.comp ht)
  have eq : t p = g (p,a) := (eg _).symm
  refine ⟨u,hu,?_,hu.continuousAt,?_,?_⟩
  · unfold u
    rw [eq,g.left_inv src]
  · have near := g.open_target.mem_nhds (eq.symm ▸ g.map_source src)
    filter_upwards [ht.continuousAt.eventually near] with q hq
    have hh := g.right_inv hq
    rw [eg] at hh
    have h₁ : (g.symm (t q)).1 = q := congrArg Prod.snd hh
    exact (congrArg f (show (q,u q) = g.symm (t q) by
      exact Prod.ext h₁.symm rfl)).trans (congrArg Prod.fst hh)
  filter_upwards [g.open_source.mem_nhds src] with z hz he
  have h : t z.1 = g z := by rw [eg,he]
  unfold u
  rw [h,g.left_inv hz]

end
end StructureCompetition.Transition45
