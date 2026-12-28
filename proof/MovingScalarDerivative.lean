module

public import WeakRootBranch

@[expose] public section

namespace Chapter10.WeakJacobian.Paper
open Filter Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {p : P} {a : ℝ} {f : P × ℝ → ℝ} {u : P → ℝ}

theorem moving_deriv_eq_fixed (hf : DifferentiableAt ℝ f (p,a))
    (hu : DifferentiableAt ℝ u p) (hu0 : u p = a)
    (hflat : ∀ q : ℝ, f (p,q) = 0) :
    fderiv ℝ (fun x => f (x,u x)) p = fderiv ℝ (fun x => f (x,a)) p := by
  let L := fderiv ℝ f (p,a)
  have hp : HasFDerivAt (fun q : ℝ => (p,q)) (ContinuousLinearMap.inr ℝ P ℝ) a := by
    exact (hasFDerivAt_const p a).prodMk (hasFDerivAt_id a)
  have he := hf.hasFDerivAt.comp a hp
  have hzero : HasFDerivAt (fun q : ℝ => f (p,q)) (0 : ℝ →L[ℝ] ℝ) a := by
    simpa [hflat] using (hasFDerivAt_const (0 : ℝ) a)
  have hl : L ∘L ContinuousLinearMap.inr ℝ P ℝ = 0 := he.unique hzero
  have hflat' (v : ℝ) : L (0,v) = 0 := congrArg (fun F : ℝ →L[ℝ] ℝ => F v) hl
  have homem : HasFDerivAt (fun x : P => (x,u x))
      ((ContinuousLinearMap.id ℝ P).prod (fderiv ℝ u p)) p :=
    (hasFDerivAt_id p).prodMk hu.hasFDerivAt
  have hbase : HasFDerivAt (fun x : P => (x,a)) (ContinuousLinearMap.inl ℝ P ℝ) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const a p)
  have hf' : HasFDerivAt f L (p,u p) := by simpa [hu0,L] using hf.hasFDerivAt
  have hm := hf'.comp p homem
  have hc := hf.hasFDerivAt.comp p hbase
  simp only [Function.comp_def] at hm hc
  rw [hm.fderiv,hc.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change L (v, fderiv ℝ u p v) = L (v,0)
  have eq : (v,fderiv ℝ u p v) = (v,0)+(0,fderiv ℝ u p v) := by simp
  rw [eq,map_add,hflat',add_zero]

#print axioms moving_deriv_eq_fixed

end Chapter10.WeakJacobian.Paper
