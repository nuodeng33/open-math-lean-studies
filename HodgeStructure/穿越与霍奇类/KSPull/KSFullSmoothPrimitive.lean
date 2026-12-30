import KSFullSmoothAtZero

namespace KSSmooth
open Complex KSSeed Filter Topology
open scoped Matrix ContDiff
noncomputable section

theorem logRegular (L : LatticeMap) (q : ℤ) : ContDiff ℝ ∞ (scaleLog L q) := by
  change ContDiff ℝ ∞ (fun x => (q:ℂ) * ((Real.pi:ℂ) * (imY L x)^2 -
    Real.pi * (imX L x)^2))
  fun_prop

theorem responseD (L : LatticeMap) (q : ℤ) (x u : Pair) :
    fderiv ℝ (fun z => Complex.exp (scaleLog L q z)) x u =
      Complex.exp (scaleLog L q x)*radial L q x u := by
  rw [(((logRegular L q).differentiable (by simp) x).hasFDerivAt.cexp).fderiv]
  simp [logDerivative]

theorem radialReal (L : LatticeMap) (q : ℤ) (x u : Pair) :
    star (radial L q x u) = radial L q x u := by
  have a (z : ℝ) : star (z:ℂ) = z := by simp
  have m (v : Pair) : star (imY L v) = imY L v := a _
  have n (v : Pair) : star (imX L v) = imX L v := a _
  simp only [radial,star_mul,star_intCast,star_ofNat,a,m,n,star_sub]
  ring

theorem radialTurn (L : LatticeMap) (q : ℤ) (x u : Pair) :
    I*radial L q x (I • u) = eta L q x u := by
  change I*((q:ℂ) * (2*Real.pi:ℂ) *
    (((L.matrix x).2.im:ℂ)*((L.matrix (I • u)).2.im:ℂ) -
     ((L.matrix x).1.im:ℂ)*((L.matrix (I • u)).1.im:ℂ))) = _
  simp [eta,KSDegree.c,Complex.mul_im]
  ring

theorem diagResponse (L : LatticeMap) (p q : ℤ) (x u : Pair) :
    response (scaleGauge L p q) u x =
      diag (radial L p x u) (radial L q x u) + potential L p q u x := by
  have nz : IsUnit (scaleGauge L p q x) := by
    rw [Matrix.isUnit_iff_isUnit_det,scaleGauge,diagDet]
    simp [isUnit_iff_ne_zero]
  apply nz.mul_left_cancel
  rw [←responseMix,compatibleFrame]
  · unfold scaleGauge anti potential
    rw [diagDiff,diagDiff,responseD,responseD,responseD,responseD,diagScale,scalePlus,
      scalePlus,diagProd]
    apply congrArg₂ diag
    · rw [←radialTurn]
      ring
    rw [←radialTurn]
    ring
  intro y
  rw [Matrix.isUnit_iff_isUnit_det,scaleGauge,diagDet]
  simp [isUnit_iff_ne_zero]

theorem stripChern (L : LatticeMap) (p q : ℤ) (x u : Pair) :
    chern (scaleGauge L p q) u x = potential L p q u x := by
  rw [chern,diagResponse,skewPart,Matrix.conjTranspose_add,diagStar,radialReal,
    radialReal,potentialSkew,add_sub_add_left_eq_sub,sub_neg_eq_add,←two_smul ℂ]
  exact inv_smul_smul₀ two_ne_zero _

theorem agreesNear {f h : Pair → R2} {z : Pair} (a : f =ᶠ[𝓝 z] h) (v : Pair) :
    diff f z v = diff h z v := by
  ext i j
  have p : (fun x => f x i j) =ᶠ[𝓝 z] (fun x => h x i j) :=
    a.mono fun _ e => congrFun (congrFun e i) j
  simp only [diff,Matrix.of_apply,p.fderiv_eq]

theorem sameNear (L : LatticeMap) (u : Pair) :
    chern (gaugeV L) u =ᶠ[𝓝 (0:Pair)] potential L (-2) 2 u := by
  filter_upwards [(localGauge L).eventuallyEq_nhds] with x hx
  rw [←stripChern,chern,chern,response,response,anti,anti,hx.eq_of_nhds,
    agreesNear hx,agreesNear hx]

theorem trueAtZero (L : LatticeMap) (u v : Pair) :
    curvature (chern (gaugeV L)) 0 u v =
      diag (flux L (-2) 0 u v) (flux L 2 0 u v) := by
  rw [←principal,curvature,curvature,agreesNear (sameNear L _),agreesNear (sameNear L _),
    (sameNear L u).eq_of_nhds,(sameNear L v).eq_of_nhds]

theorem primitiveFails (j : Bool) :
    let F := curvature (chern (gaugeV (mid j))) 0
    F (displacement KSDegree.X) (displacement KSDegree.XI) +
    F (displacement KSDegree.Y) (displacement KSDegree.YI) ≠ 0 := by
  dsimp only
  simp only [trueAtZero,latticeCurvature,scalePlus]
  have e := KSDegree.midDegrees j
  unfold KSDegree.Line.dx KSDegree.Line.dy at e
  intro h
  have z := congrFun (congrFun h 0) 0
  simp [e.1,e.2,diag,KSDegree.nz] at z

end
end KSSmooth