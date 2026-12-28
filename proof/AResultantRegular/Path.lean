module

public import AResultantRegular.Vertical
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
namespace MultiplicationBudget.AResultant.Regular
open Polynomial
noncomputable section

theorem square_dvd_of_value_derivative {K : Type*} [Field K] (f : K[X]) (l : K)
    (hf : f.eval l=0) (hd : f.derivative.eval l=0) : (X-C l)^2∣f := by
  by_cases hz : f=0
  · rw [hz]; exact dvd_zero _
  have h : 1<f.rootMultiplicity l := (one_lt_rootMultiplicity_iff_isRoot hz).2 ⟨hf,hd⟩
  exact dvd_trans (pow_dvd_pow _ (by omega : 2≤f.rootMultiplicity l)) (f.pow_rootMultiplicity_dvd l)

def bieval (f : ℝ[X][X]) (q : ℝ × ℝ) := (f.eval (C q.1)).eval q.2

theorem bieval_sum (f : ℝ[X][X]) (u l : ℝ) :
    bieval f (u,l)=∑ j∈Finset.range (f.natDegree+1), (f.coeff j).eval l*u^j := by
  unfold bieval
  rw [eval_eq_sum_range (p:=f) (C u)]
  change evalRingHom l (∑ i ∈ Finset.range (f.natDegree+1), f.coeff i * C u ^ i)=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp

theorem bieval_differentiable (f : ℝ[X][X]) (q : ℝ × ℝ) : DifferentiableAt ℝ (bieval f) q := by
  have he : bieval f=fun q => ∑ j∈Finset.range (f.natDegree+1), (f.coeff j).eval q.2*q.1^j := by
    funext q; exact bieval_sum f q.1 q.2
  rw [he]
  fun_prop

theorem bieval_derivative_u (f : ℝ[X][X]) (u l : ℝ) :
    deriv (fun v=>bieval f (v,l)) u=(f.derivative.eval (C u)).eval l := by
  have he (v : ℝ) : (f.map (evalRingHom l)).eval v=bieval f (v,l) := by
    unfold bieval
    simpa using (eval_map_apply (p:=f) (evalRingHom l) (C v))
  rw [show (fun v=>bieval f (v,l)) = fun v=>(f.map (evalRingHom l)).eval v from funext fun v=>(he v).symm]
  rw [Polynomial.deriv,derivative_map]
  simpa using (eval_map_apply (p:=f.derivative) (evalRingHom l) (C u))

theorem nested_eval_substitute (f : ℝ[X][X]) (U : ℝ[X]) (l : ℝ) :
    (f.eval U).eval l=bieval f (U.eval l,l) := by
  rw [bieval_sum,eval_eq_sum_range (p:=f) U]
  change evalRingHom l (∑ i ∈ Finset.range (f.natDegree+1), f.coeff i * U ^ i)=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp

theorem bieval_line_derivative (f : ℝ[X][X]) (u l k : ℝ) :
    ((f.eval (C u+C k*(X-C l))).derivative).eval l =
      k*deriv (fun s=>bieval f (s,l)) u + deriv (fun s=>bieval f (u,s)) l := by
  let H := fderiv ℝ (bieval f) (u,l)
  have hh : HasFDerivAt (bieval f) H (u,l) := (bieval_differentiable f _).hasFDerivAt
  have hu := hh.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u l))
  have hl := hh.comp_hasDerivAt l ((hasDerivAt_const l u).prodMk (hasDerivAt_id l))
  have hU : deriv (fun s=>bieval f (s,l)) u=H (1,0) := by simpa [Function.comp_def] using hu.deriv
  have hL : deriv (fun s=>bieval f (u,s)) l=H (0,1) := by simpa [Function.comp_def] using hl.deriv
  let V : ℝ[X] := C u+C k*(X-C l)
  have v0 : V.eval l=u := by simp [V]
  have vd : V.derivative.eval l=k := by simp [V,derivative_add,derivative_mul]
  have hv : HasDerivAt (fun s=> (V.eval s,s)) (k,1) l := by
    exact (vd ▸ V.hasDerivAt l).prodMk (hasDerivAt_id l)
  have hd : HasDerivAt (fun s=>bieval f (V.eval s,s)) (H (k,1)) l := by
    have hh' : HasFDerivAt (bieval f) H (V.eval l,l) := by rw [v0];exact hh
    exact HasFDerivAt.comp_hasDerivAt (f:=fun s => (V.eval s,s)) l hh' hv
  have he : (fun s=>(f.eval V).eval s)=fun s=>bieval f (V.eval s,s) := funext (nested_eval_substitute f V)
  have hD : (f.eval V).derivative.eval l = H (k,1) := by
    have h := (f.eval V).hasDerivAt l
    rw [he] at h
    exact h.unique hd
  change (f.eval V).derivative.eval l = _
  rw [hD,hU,hL]
  have hp : (k,1)=k • ((1,0):ℝ×ℝ)+(0,1) := by ext <;> simp
  rw [hp,map_add,map_smul]
  rfl

theorem horizontal_exclusion (p : Pencil ℝ) (h : p.Bounds) (hc : IsCoprime p.c p.c.derivative)
    (l u k : ℝ) (hc0 : p.c.eval l≠0) (hsep : p.Q.Separable) (hcom : p.common l u)
    (hf : k*deriv (fun s=>bieval p.f (s,l)) u+deriv (fun s=>bieval p.f (u,s)) l=0)
    (hg : k*deriv (fun s=>bieval p.g (s,l)) u+deriv (fun s=>bieval p.g (u,s)) l=0) : False := by
  let U : ℝ[X] := C u+C k*(X-C l)
  have hU : U.eval l=u := by simp [U]
  have h0 : (p.f.eval U).eval l=0 := by rw [nested_eval_substitute,hU]; exact hcom.1
  have h1 : (p.g.eval U).eval l=0 := by rw [nested_eval_substitute,hU]; exact hcom.2
  have hd0 : (p.f.eval U).derivative.eval l=0 := (bieval_line_derivative p.f u l k).trans hf
  have hd1 : (p.g.eval U).derivative.eval l=0 := (bieval_line_derivative p.g u l k).trans hg
  exact resultant_simple_exclusion p h hc l hc0 hsep
    (one_common_root p.f p.g p.f_le p.g_le ((X-C l)^2) U
      (square_dvd_of_value_derivative _ _ h0 hd0) (square_dvd_of_value_derivative _ _ h1 hd1))
end
end MultiplicationBudget.AResultant.Regular
