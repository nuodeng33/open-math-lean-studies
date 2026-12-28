module
public import Ch6Upper.Plane56Implicit
public import Ch6Upper.Plane56Ranges

@[expose] public section

/-! Local solution of the physical cubic constraint. The reference size
    used in the sign choice is fixed as the coefficients vary. -/
namespace Ch6Upper.Plane56
open Set Filter Topology JetWords.LowPlane
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

def side (x : TargetSpace) : ℝ := size (x 5) (x 4) (x 3)
def projected (ψ : TargetSpace → TargetSpace) (i : Fin 55) (y : Block) := ψ (target y) i

def choiceBox (ψ : TargetSpace → TargetSpace) : Prop :=
  (∃ δ, ChartBranch Pos.point ψ δ) ∨ (∃ δ, ChartBranch Neg.point ψ δ)

theorem good_at {ψ : TargetSpace → TargetSpace} (hb : choiceBox ψ)
    {y : Block} (hy : ∀ j, |y j| ≤ radius) :
    AnalyticAt ℝ ψ (target y) ∧ ∀ᶠ x in 𝓝 y,
      InChart (ψ (target x)) ∧ chart (ψ (target x)) = target x := by
  have h : ∀ {p : List Int} {δ : ℝ}, ChartBranch p ψ δ →
      (∀ z, closed p z → InChart z) →
      AnalyticAt ℝ ψ (target y) ∧ ∀ᶠ x in 𝓝 y,
        InChart (ψ (target x)) ∧ chart (ψ (target x)) = target x := by
    intro p δ hd bound
    have loc : ∀ i, |target y i - center i| < δ :=
      fun i => (target_close y hy i).trans_lt hd.margin
    have ct : Continuous target := by
      rw [show target = (fun w => padL w + center) from funext target_eq]
      exact padL.continuous.add continuous_const
    have small : ∀ᶠ x in 𝓝 y, ∀ i, |target x i - center i| < δ := by
      refine Filter.eventually_all.mpr (fun i => ?_)
      have ci : Continuous (fun x => |target x i - center i|) :=
        (((continuous_apply i).comp ct).sub continuous_const).abs
      exact ci.continuousAt.eventually (gt_mem_nhds (loc i))
    refine ⟨(hd.solves _ loc).2.1,?_⟩
    filter_upwards [small] with x hx
    exact ⟨bound _ (hd.stays _ hx),(hd.solves _ hx).1⟩
  rcases hb with ⟨_,hp⟩|⟨_,hn⟩
  · exact h hp (fun _ he => (Pos.enclosure he).1)
  · exact h hn (fun _ he => (Neg.enclosure he).1)

theorem target_analytic (x : Block) : AnalyticAt ℝ target x := by
  rw [show target = (fun w => padL w + center) from funext target_eq]
  exact (padL.analyticAt x).add analyticAt_const

theorem projected_analytic {ψ : TargetSpace → TargetSpace} {y : Block}
    (hy : AnalyticAt ℝ ψ (target y)) (i : Fin 55) : AnalyticAt ℝ (projected ψ i) y :=
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:= fun _ : Fin 55 => ℝ) i).analyticAt
    (ψ (target y))).comp (f:=ψ ∘ target) (x:=y) (hy.comp (target_analytic y))

structure SimpleRoot (x : TargetSpace) (ψ : TargetSpace → TargetSpace) (δ v : ℝ) : Prop where
  box : choiceBox ψ
  sign : δ = 1 ∨ δ = -1
  nonzero : side x * δ * v ≠ 0
  bounded : ∀ j, |rescale (side x) δ (x,v) j| ≤ radius
  zero : equation (projected ψ 0) (projected ψ 1) (side x) δ (x,v) = 0
  simple : ∃ d : ℝ, 0 < d ∧ HasDerivAt
    (fun t => equation (projected ψ 0) (projected ψ 1) (side x) δ (x,t)) d v

theorem find_root {x : TargetSpace} (hr : 0 < side x)
    (small : Small (high x) (side x))
    {p n : TargetSpace → TargetSpace} {δp δn : ℝ}
    (hp : ChartBranch Pos.point p δp) (hn : ChartBranch Neg.point n δn) :
    ∃ ψ δ v, SimpleRoot x ψ δ v := by
  let R := side x
  obtain ⟨a,b,c,Ae,Be,Ce,ha,hb,hc,edge⟩ := normal_triple (x 5) (x 4) (x 3) hr
  change x 5 = R^51 * a at Ae
  change x 4 = R^52 * b at Be
  change x 3 = R^53 * c at Ce
  have hA : x 5 / R^51 = a := (div_eq_iff (pow_pos hr 51).ne').mpr (Ae.trans (mul_comm _ _))
  have hB : x 4 / R^52 = b := (div_eq_iff (pow_pos hr 52).ne').mpr (Be.trans (mul_comm _ _))
  have hC : x 3 / R^53 = c := (div_eq_iff (pow_pos hr 53).ne').mpr (Ce.trans (mul_comm _ _))
  obtain ⟨t,u,branch,which⟩ := JetWords.LowPlane.choose
    (Pos.realization hp).2 (Neg.realization hn).2 b
  have ex : ∃ ψ, choiceBox ψ ∧ t = projected ψ 0 ∧ u = projected ψ 1 := by
    rcases which with hp'|hn'
    · exact ⟨p, Or.inl ⟨δp,hp⟩, hp'⟩
    · exact ⟨n, Or.inr ⟨δn,hn⟩, hn'⟩
  obtain ⟨ψ,hbox,rfl,rfl⟩ := ex
  have ab (δ : ℝ) (h : δ = 1 ∨ δ = -1) : |δ| = 1 := by
    rcases h with h|h <;> simp [h]
  obtain ⟨δ,v,d,sgn,bv,zero,deriv,pos⟩ := signed_scale ha hb hc edge
    (fun δ => projected ψ 0 ∘ scaled (high x) R δ)
    (fun δ => projected ψ 1 ∘ scaled (high x) R δ)
    (fun δ e => branch.window hr small (ab δ e))
  have hd : δ ≠ 0 := by intro h; simpa [h] using ab δ sgn
  have hv : 0 < v := by linarith [bv.1]
  have same : (fun t => equation (projected ψ 0) (projected ψ 1) R δ (x,t)) =
      JetWords.LowPlane.residual a b c δ (projected ψ 0 ∘ scaled (high x) R δ)
        (projected ψ 1 ∘ scaled (high x) R δ) := by
    funext t
    simp only [equation,hA,hB,hC]
  refine ⟨ψ,δ,v,hbox,sgn,mul_ne_zero (mul_ne_zero hr.ne' hd) hv.ne',
    scaled_bound hr small (ab δ sgn) bv.1.le,?_,d,pos,?_⟩
  · exact (congrFun same v).trans zero
  · rw [← same] at deriv
    exact deriv

theorem SimpleRoot.lift {x : TargetSpace} {ψ : TargetSpace → TargetSpace} {δ v : ℝ}
    (a : SimpleRoot x ψ δ v) :
    ∃ g : TargetSpace → ℝ, g x = v ∧ DifferentiableAt ℝ g x ∧
      ∀ᶠ y in 𝓝 x, equation (projected ψ 0) (projected ψ 1) (side x) δ (y,g y) = 0 := by
  obtain ⟨d,hd,deriv⟩ := a.simple
  have han := (good_at a.box a.bounded).1
  exact move_simple_zero (equation_analytic a.nonzero
    (projected_analytic han 0) (projected_analytic han 1)) a.zero deriv hd.ne'

#print axioms good_at
#print axioms find_root
#print axioms SimpleRoot.lift
end
end Ch6Upper.Plane56
