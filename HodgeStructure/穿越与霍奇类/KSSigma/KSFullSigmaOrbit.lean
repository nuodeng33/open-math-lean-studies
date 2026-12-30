import KSFullSigmaTranslate

namespace KSDegree
open Complex KSSeed Filter Topology
open scoped Matrix
noncomputable section

def scaleU (j : Bool) (n : ℕ) (x : ℂ) := toC (initial j) * (n*x)

theorem initialUnit (j : Bool) : toC (initial j) ≠ 0 := by cases j <;> simp [toC,initial]

theorem thetaLive (j : Bool) (n : ℕ) (hn : 0<n) (f : ℂ → ℂ)
    (h : Differentiable ℂ f) (u : ℂ) (hu : f u ≠ 0) :
    ∃ x, theta (scaleU j n x) ≠ 0 ∧ f x ≠ 0 := by
  obtain ⟨t,ht⟩ := KSSeed.nonzero
  let x := t / ((toC (initial j)) * n)
  have p : scaleU j n x = t := by
    rw [scaleU,←mul_assoc]
    exact mul_div_cancel₀ _ (mul_ne_zero (initialUnit _) (by exact_mod_cast hn.ne'))
  have q : theta (scaleU j n x) ≠ 0 := p.symm ▸ ht
  have e : Continuous (fun z => theta (scaleU j n z)) := by
    apply thetaEntire.continuous.comp
    unfold scaleU
    fun_prop
  by_contra! k
  have z : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [e.continuousAt.eventually_ne q] with v hv using k _ hv
  have m := AnalyticOnNhd.eq_of_eventuallyEq
    (h.differentiableOn.analyticOnNhd isOpen_univ) analyticOnNhd_const z
  exact hu (congrFun m u)

def path (j : Bool) (n : ℕ) (x v : ℂ) : Pair :=
  (x,(v-scaleU j n x)/n)

theorem shiftAt (j : Bool) (n : ℕ) (hn : 0<n) (x v y : ℂ) (r s : ℤ)
    (h : n*y-(v-scaleU j n x) = r+s*I) :
    path j n x v + move n ((0,0),(r,s)) = (x,y) := by
  have k : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  apply Prod.ext
  · simp [path,move,displacement]
  simp [path,move,displacement]
  rw [←h]
  field_simp
  ring

namespace Vector
variable {j : Bool} {n : ℕ} {hn : 0<n} {L : Line} {w : Pair → Column}
    (s : Vector (U j n hn) L w) (nw : ∃ z, w z ≠ 0) (hd : (n:ℤ)^2 ≤ 2*(2*L.dx+L.dy))
include s nw hd

theorem crosses :
    ∃ x, theta (scaleU j n x) ≠ 0 ∧
         ∀ v, ∃ a, alternate (before j) n w a (path j n x v) 1 ≠ 0 := by
  have d : (0:ℤ)<(n:ℤ)^2 := by positivity
  obtain ⟨⟨u,y⟩,hy⟩ := s.nontrivial nw (by omega)
  have f := s.projected
  obtain ⟨x,hx,p⟩ := thetaLive j n hn (fun z => w (z,y) 1) (f.row y).entire u hy
  obtain ⟨a,_⟩ := f.bounds ⟨(u,y),hy⟩
  unfold Line.dx at a
  rw [Line.ratioD,←Line.dx,(coverDegrees j n hn).1] at a
  have b : ((detLine (U j n hn)).ratio L).dy < (n:ℤ)^2 := by
    rw [Line.dy,Line.ratioD,←Line.dy,(coverDegrees j n hn).2]
    change 0 ≤ 0-L.dx at a
    change (n:ℤ)^2-L.dy < _
    omega
  refine ⟨x,hx,?_⟩
  intro v
  obtain ⟨z,r,t,hz,nz⟩ := f.restrictOrbit x y p n hn b (v-scaleU j n x)
  refine ⟨((0,0),(r,t)),?_⟩
  rw [alternate,shiftAt j n hn x v z r t hz,LatticeMap.mulDiag]
  exact mul_ne_zero ((before j).diagUnit _ _) nz

omit nw in
theorem sameAxis (a b : Period) (z : Pair) :
    spread (alternate (before j) n w a) (alternate (before j) n w b) z = 0 := by
  have p := translatedVector (before j) n hn s a
  have q := translatedVector (before j) n hn s b
  apply p.aligned q _ z
  have u := (coverDegrees j n hn).1
  have v := (coverDegrees j n hn).2
  simp only [Line.dx,Line.dy,Line.ratioD,Line.productD,Line.translatedD] at u v hd ⊢
  change 2*((detLine (U j n hn)).D X XI-_) + ((detLine (U j n hn)).D Y YI-_) ≤ 0
  omega

end Vector
end
end KSDegree