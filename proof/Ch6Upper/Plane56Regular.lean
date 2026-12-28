module
public import Ch6Upper.Plane56LocalProgram
public import Ch6Upper.Plane56Output

@[expose] public section

/-! A differentiable local choice with an actual right inverse. The scalar
    solving the cubic constraint is allowed to depend on all 55 coefficients. -/
namespace Ch6Upper.Plane56
open Filter Topology Polynomial JetWords.LowPlane
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3800000

theorem differentiable_lows {z a : TargetSpace → TargetSpace} {x : TargetSpace}
    (hz : DifferentiableAt ℝ z x) (ha : DifferentiableAt ℝ a x) :
    DifferentiableAt ℝ (fun y => lows (z y) (a y)) x := by
  refine differentiableAt_pi.mpr fun i => ?_
  simp only [lows]
  by_cases h : i.val = 52
  · simp only [ite_eq_left h]
    exact (differentiableAt_pi.mp hz _).add (differentiableAt_pi.mp ha _)
  simp only [ite_eq_right h]
  by_cases h' : i.val = 53
  · simp only [ite_eq_left h']
    exact (differentiableAt_pi.mp hz _).add (differentiableAt_pi.mp ha _)
  simp only [ite_eq_right h']
  by_cases h'' : i.val = 54
  · simp only [ite_eq_left h'']
    exact (differentiableAt_pi.mp hz _).add (differentiableAt_pi.mp ha _)
  simp only [ite_eq_right h'']
  exact differentiableAt_pi.mp hz _

theorem differentiable_divide {s : TargetSpace → ℝ} {x : TargetSpace}
    (hs : DifferentiableAt ℝ s x) (hn : s x ≠ 0) :
    DifferentiableAt ℝ (fun y => divide y (s y)) x := by
  refine differentiableAt_pi.mpr fun i => ?_
  have hi : DifferentiableAt ℝ (fun y : TargetSpace => y) x := differentiableAt_id
  have hc : DifferentiableAt ℝ (fun y : TargetSpace => y i) x := differentiableAt_pi.mp hi i
  have hp : DifferentiableAt ℝ (fun y => s y ^ (56-i.val)) x := hs.pow _
  change DifferentiableAt ℝ (fun y : TargetSpace => y i / s y ^ (56-i.val)) x
  simp only [div_eq_mul_inv]
  exact hc.mul (hp.inv (pow_ne_zero _ hn))

def LocalRegular (x : TargetSpace) : Prop :=
  ∃ f : TargetSpace → ProgramParams, DifferentiableAt ℝ f x ∧
    (∀ᶠ y in 𝓝 x, Realized (f y) y) ∧ Function.Surjective (fderiv ℝ finalImage (f x))

theorem SimpleRoot.regular {x : TargetSpace} {ψ : TargetSpace → TargetSpace} {δ v : ℝ}
    (h : SimpleRoot x ψ δ v) : LocalRegular x := by
  obtain ⟨g,hg,dg,root⟩ := h.lift
  let s : TargetSpace → ℝ := fun y => side x*δ*g y
  let b : TargetSpace → Block := fun y => rescale (side x) δ (y,g y)
  let z : TargetSpace → TargetSpace := fun y => ψ (target (b y))
  let a : TargetSpace → TargetSpace := fun y => divide y (s y)
  let f : TargetSpace → ProgramParams := params ψ (side x) δ g
  have hs : s x ≠ 0 := by
    dsimp only [s]
    rw [hg]
    exact h.nonzero
  have small : ∀ j, |b x j| ≤ radius := by
    dsimp only [b]
    rw [hg]
    exact h.bounded
  have ds : DifferentiableAt ℝ s x := (differentiableAt_const _).mul dg
  have da : DifferentiableAt ℝ a x := differentiable_divide ds hs
  have dp : DifferentiableAt ℝ (fun y => (y,g y)) x :=
    (differentiableAt_id : DifferentiableAt ℝ id x).prodMk dg
  have hr : DifferentiableAt ℝ (rescale (side x) δ) (x,g x) :=
    (rescale_analytic (R:=side x) (δ:=δ) (p:=(x,g x)) hs).differentiableAt
  have db : DifferentiableAt ℝ b x :=
    DifferentiableAt.comp (f:=fun y => (y,g y)) (g:=rescale (side x) δ) x hr dp
  obtain ⟨han,within⟩ := good_at h.box small
  have dz : DifferentiableAt ℝ z x :=
    DifferentiableAt.comp (f:=b) (g:=ψ ∘ target) x
      (han.comp (target_analytic (b x))).differentiableAt db
  have df : DifferentiableAt ℝ f x :=
    (differentiable_lows dz da).prodMk ((differentiableAt_pi.mp da 5).prodMk
      ((differentiableAt_pi.mp da 4).prodMk ds))
  have nz : ∀ᶠ y in 𝓝 x, s y ≠ 0 := ds.continuousAt.eventually_ne hs
  have charts : ∀ᶠ y in 𝓝 x, InChart (z y) ∧ chart (z y) = target (b y) :=
    db.continuousAt.eventually within
  have solves : ∀ᶠ y in 𝓝 x, Realized (f y) y := by
    filter_upwards [nz,charts,root] with y hy cy ey
    exact realize (ψ:=ψ) (R:=side x) (δ:=δ) (g:=g) hy h.sign cy.1 cy.2 ey
  exact ⟨f,df,solves,onto_of_section df (solves.mono fun _ he => he.2.2.2.2.1)⟩

theorem LocalRegular.realizes {x : TargetSpace} (h : LocalRegular x) :
    ∃ q : ProgramParams, Realized q x ∧ Function.Surjective (fderiv ℝ finalImage q) := by
  obtain ⟨f,_,hf,hder⟩ := h
  exact ⟨f x,hf.self_of_nhds,hder⟩

#print axioms differentiable_lows
#print axioms SimpleRoot.regular
#print axioms LocalRegular.realizes
end
end Ch6Upper.Plane56
