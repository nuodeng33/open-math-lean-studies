import KSFullOrientMetric

namespace KSClifford.System
noncomputable section
variable {I N : Type*} [Fintype N] [DecidableEq N] [Fintype I]
variable (F : System ℝ I N)

def length (x : I → ℝ) := Real.sqrt (F.dot x x)
def unit (x : I → ℝ) := (F.length x)⁻¹ • x

theorem lengthPos {x : I → ℝ} (h : 0 < F.dot x x) : 0 < F.length x :=
  Real.sqrt_pos.mpr h

theorem unitFixed {x : I → ℝ} (h : F.dot x x = 1) : F.unit x = x := by
  rw [unit,length,h,Real.sqrt_one,inv_one,one_smul]

theorem unscale {x : I → ℝ} (h : 0 < F.dot x x) : F.length x • F.unit x = x := by
  rw [unit,smul_inv_smul₀ (F.lengthPos h).ne']

theorem unitNorm {x : I → ℝ} (h : 0 < F.dot x x) : F.dot (F.unit x) (F.unit x) = 1 := by
  rw [unit,dotScale,dot_m,←mul_assoc,←mul_inv,←pow_two,length,Real.sq_sqrt h.le,
    inv_mul_cancel₀ h.ne']

theorem unitPerp {x y : I → ℝ} (h : F.dot x y = 0) : F.dot (F.unit x) (F.unit y) = 0 := by
  rw [unit,unit,dotScale,dot_m,h,mul_zero,mul_zero]

theorem normalized {a b c : I → ℝ} (h : F.orthogonalTriple a b c) :
    F.frame (F.unit a) (F.unit b) (F.unit c) := by
  obtain ⟨u,v,w,s,t,r⟩ := h
  exact ⟨⟨F.unitNorm s,F.unitNorm t,F.unitPerp u⟩,F.unitNorm r,F.unitPerp v,F.unitPerp w⟩

omit [Fintype I] in
theorem rescaled {a b c : I → ℝ} {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    sameOrientation a b c (p • a) (q • b) (r • c) := by
  refine ⟨!![p,0,0; 0,q,0; 0,0,r],?_,?_⟩
  · simpa [Matrix.det_fin_three] using mul_pos (mul_pos hp hq) hr
  ext i j
  fin_cases i <;> simp [bundleRows,Matrix.mul_apply,Fin.sum_univ_three]

omit [Fintype I] in
theorem transitiveFrame {a b c x y z u v w : I → ℝ}
    (h : sameOrientation a b c x y z) (k : sameOrientation x y z u v w) :
    sameOrientation a b c u v w := by
  obtain ⟨M,hm,em⟩ := h
  obtain ⟨L,hl,el⟩ := k
  exact ⟨L*M,by rw [Matrix.det_mul]; exact mul_pos hl hm,by rw [el,em,Matrix.mul_assoc]⟩

theorem orientedUnits {a b c x y z : I → ℝ} (u : F.orthogonalTriple a b c)
    (v : F.orthogonalTriple x y z) (h : sameOrientation a b c x y z) :
    sameOrientation (F.unit a) (F.unit b) (F.unit c) (F.unit x) (F.unit y) (F.unit z) := by
  obtain ⟨_,_,_,r,s,t⟩ := u
  obtain ⟨_,_,_,i,j,k⟩ := v
  have q : sameOrientation (F.unit a) (F.unit b) (F.unit c) a b c := by
    have z := rescaled (a:=F.unit a) (b:=F.unit b) (c:=F.unit c)
      (F.lengthPos r) (F.lengthPos s) (F.lengthPos t)
    rwa [F.unscale r,F.unscale s,F.unscale t] at z
  exact transitiveFrame (transitiveFrame q h)
    (rescaled (inv_pos.mpr (F.lengthPos i)) (inv_pos.mpr (F.lengthPos j))
      (inv_pos.mpr (F.lengthPos k)))

theorem orbitMetric [DecidableEq I] {a b c x y z : I → ℝ} (u : F.orthogonalTriple a b c)
    (v : F.orthogonalTriple x y z) (h : sameOrientation a b c x y z) :
    F.metric (F.unit x) (F.unit y) (F.unit z) =
      F.metric (F.unit a) (F.unit b) (F.unit c) :=
  F.metricEq (F.normalized u) (F.normalized v) (F.orientedUnits u v h)

end
end KSClifford.System
