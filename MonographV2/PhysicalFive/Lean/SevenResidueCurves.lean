import SevenResidueProductJets

/-! Directional Taylor coefficients of the original model and shape. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
open Filter Topology
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
def curve (x k y : D) (t : ℝ) : D := x + t • k + t^2 • y

theorem curve_analytic (x k y : D) : AnalyticAt ℝ (curve x k y) 0 := by
  exact (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).add
    ((analyticAt_id.pow 2).smul analyticAt_const)

theorem curve_zero (x k y : D) : curve x k y 0 = x := by simp [curve]

theorem curve_jets (x k y : D) :
    deriv (curve x k y) 0 = k ∧ deriv (deriv (curve x k y)) 0 = (2:ℝ) • y ∧
    deriv (deriv (deriv (curve x k y))) 0 = 0 := by
  have h : deriv (curve x k y) = fun t => k + (2*t) • y := by
    funext t
    have d : HasDerivAt (curve x k y) (k + (2*t) • y) t := by
      simpa using! (((hasDerivAt_id' t).smul_const k).const_add x).add
        (((hasDerivAt_id' t).pow 2).smul_const y)
    exact d.deriv
  have j : deriv (deriv (curve x k y)) = fun _ => (2:ℝ) • y := by
    rw [h]
    funext t
    simpa using ((((hasDerivAt_id' t).const_mul 2).smul_const y).const_add k).deriv
  rw [j,h]
  simp

end

section
variable {m : ℕ} {Z : ℝ → Fin m → ℝ}

theorem eval_jets (h : AnalyticAt ℝ Z 0) (i : Fin m) :
    iteratedDeriv 1 (fun t => Z t i) 0 = deriv Z 0 i ∧
    iteratedDeriv 2 (fun t => Z t i) 0 = deriv (deriv Z) 0 i ∧
    iteratedDeriv 3 (fun t => Z t i) 0 = deriv (deriv (deriv Z)) 0 i := by
  have e {F : ℝ → Fin m → ℝ} (a : AnalyticAt ℝ F 0) :
      deriv (fun t => F t i) =ᶠ[nhds 0] fun t => deriv F t i :=
    a.eventually_analyticAt.mono fun _ b =>
      (hasDerivAt_pi.mp b.differentiableAt.hasDerivAt i).deriv
  have e₂ : deriv (deriv (fun t => Z t i)) =ᶠ[nhds 0] (fun t => deriv (deriv Z) t i) :=
    (Filter.EventuallyEq.deriv (e h)).trans (e h.deriv)
  rw [iteratedDeriv_succ (n:=2),iteratedDeriv_succ (n:=1),iteratedDeriv_one]
  exact ⟨(e h).self_of_nhds,e₂.self_of_nhds,e₂.deriv_eq.trans (e h.deriv.deriv).self_of_nhds⟩

end

def liftJ (x k y : K) : Jet := ⟨x,k,2*y,0⟩

theorem jet_scalar {x k y : ℝ} {a b c : K}
    (hx : FRed x a) (hk : FRed k b) (hy : FRed y c) :
    Jet.Tracks (curve x k y) (liftJ a b c) := by
  let p := Jet.Tracks.time
  have h : Jet.Tracks (curve x k y)
      (((Jet.val a).add ((⟨0,1,0,0⟩ : Jet).mul (Jet.val b))).add
        (((⟨0,1,0,0⟩ : Jet).mul (⟨0,1,0,0⟩ : Jet)).mul (Jet.val c))) :=
    ((Jet.Tracks.const hx).add (p.mul (Jet.Tracks.const hk))).add
      (p.sq.mul (Jet.Tracks.const hy))
  simpa [Jet.val,Jet.add,Jet.mul,liftJ,show (1:K)+1=2 from one_add_one_eq_two] using h

def jetZ (a b c : Input K) : Input Jet :=
  ((fun i => liftJ (a.1 i) (b.1 i) (c.1 i)),
    (fun i => liftJ (a.2.1 i) (b.2.1 i) (c.2.1 i)),
    (fun i => liftJ (a.2.2.1 i) (b.2.2.1 i) (c.2.2.1 i)),
    liftJ a.2.2.2.1 b.2.2.2.1 c.2.2.2.1,liftJ a.2.2.2.2 b.2.2.2.2 c.2.2.2.2)

theorem curve_coordinates {x k y : Marks45.Chart} {a b c : Input K}
    (hx : RInput x a) (hk : RInput k b) (hy : RInput y c) :
    Jet.ChartTrack (curve x k y) (jetZ a b c) :=
  ⟨fun i => jet_scalar (hx.frame i) (hk.frame i) (hy.frame i),
   fun i => jet_scalar (hx.left i) (hk.left i) (hy.left i),
   fun i => jet_scalar (hx.right i) (hk.right i) (hy.right i),
   jet_scalar hx.sigma hk.sigma hy.sigma,jet_scalar hx.pi hk.pi hy.pi⟩

theorem zero_input : RInput 0 0 :=
  ⟨fun _ => FRed.of_nat 0,fun _ => FRed.of_nat 0,fun _ => FRed.of_nat 0,
    FRed.of_nat 0,FRed.of_nat 0⟩

#print axioms curve_jets
#print axioms eval_jets
#print axioms curve_coordinates
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
