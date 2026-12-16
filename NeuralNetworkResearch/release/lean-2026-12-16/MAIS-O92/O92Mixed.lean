import O92Model
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # MAIS-O92: true second Fréchet derivatives in physical parameters
We use output contrasts (sum zero), removing a log-normalizer derivative
exactly. No claim about Hessian blocks is an assumption of this file. -/

open Real Filter Topology

namespace O92
noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ}

theorem along (p d : E) :
    HasDerivAt (fun t : ℝ => p + t • d) d 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add p)

theorem first (hf : ContDiff ℝ 2 f) (p d : E) :
    HasDerivAt (fun t : ℝ => f (p+t • d)) (fderiv ℝ f p d) 0 := by
  have h := ((hf.differentiable (by norm_num)) (p + (0:ℝ) • d)).hasFDerivAt
  simpa using h.comp_hasDerivAt 0 (along p d)

set_option maxHeartbeats 1000000 in
theorem second (hf : ContDiff ℝ 2 f) (p d z : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (p + t • d) z)
      (fderiv ℝ (fderiv ℝ f) p d z) 0 := by
  have hc : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h := (hc.differentiable le_rfl (p + (0:ℝ) • d)).hasFDerivAt
  simpa only [map_zero, add_zero, zero_smul, Function.comp_def] using
    (h.comp_hasDerivAt 0 (along p d)).clm_apply (hasDerivAt_const (0:ℝ) z)

end

variable {G : Type*} [Fintype G] [AddGroup G]

def out (z : G → ℝ) : Param G :=
  WithLp.toLp 2 (fun i => if i.1 = 2 then z i.2 else 0)

def Input (d : Param G) := ∀ c, d (2,c) = 0

omit [AddGroup G] in
theorem horizontal {p d : Param G} (hp : ConstOut p) (hd : Input d) (t : ℝ) :
    ConstOut (p + t • d) := by
  intro i j
  simp only [PiLp.add_apply, PiLp.smul_apply, hd i, hd j, smul_zero, add_zero, hp i j]

theorem horizontal_zero (β : ℝ) {p d : Param G} (hp : ConstOut p) (hd : Input d) :
    fderiv ℝ (loss β) p d = 0 := by
  have he : (fun t : ℝ => loss β (p+t • d)) = fun _ => log (Fintype.card G : ℝ) :=
    funext fun t => flat_loss β (horizontal hp hd t)
  have h := first (smooth β) p d
  rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

theorem input_hessian_zero (β : ℝ) {p d u : Param G} (hp : ConstOut p) (hd : Input d)
    (hu : Input u) : fderiv ℝ (fderiv ℝ (loss β)) p d u = 0 := by
  have he : (fun t : ℝ => fderiv ℝ (loss β) (p+t • d) u) = fun _ => 0 :=
    funext fun t => horizontal_zero β (horizontal hp hd t) hu
  have h := second (smooth β) p d u
  rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

private theorem one_cost (β : ℝ) {p : Param G} (hp : ConstOut p)
    {z : G → ℝ} (hz : ∑ c, z c = 0) (a b : G) :
    HasDerivAt (fun t : ℝ => cost β (p+t • out z) a b)
      (-(gate β p a b * z (a+b))) 0 := by
  let H := gate β p a b
  let w (c : G) (t : ℝ) := H * (p (2,c) + t*z c)
  have hw (c : G) : HasDerivAt (w c) (H * z c) 0 := by
    simpa [w] using (((hasDerivAt_id' (0:ℝ)).mul_const (z c)).const_add (p (2,c))).const_mul H
  have dn : HasDerivAt (fun t => ∑ c, exp (w c t)) 0 0 := by
    have hh := HasDerivAt.fun_sum (u:=Finset.univ) (fun c _ => (hw c).exp)
    have hzero : (∑ c, exp (w c 0) * (H * z c)) = 0 := by
      have hx (c : G) : w c 0 = H * p (2,0) := by simp [w,hp c 0]
      simp_rw [hx]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hz, mul_zero, mul_zero]
    rw [hzero] at hh
    exact hh
  have hpos : 0 < ∑ c, exp (w c 0) :=
    Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  have h := (dn.log hpos.ne').sub (hw (a+b))
  have ho (u : G) : out z (2,u) = z u := by simp [out]
  have hg (t : ℝ) : gate β (p+t • out z) a b = H := by
    simp [gate, out, H]
  simp only [cost, normalizer, hg, PiLp.add_apply, PiLp.smul_apply, ho, smul_eq_mul]
  simpa only [zero_div, zero_sub, w] using h

theorem output_gradient (β : ℝ) {p : Param G} (hp : ConstOut p)
    {z : G → ℝ} (hz : ∑ c, z c = 0) :
    fderiv ℝ (loss β) p (out z) =
      (∑ a, ∑ b, -(gate β p a b * z (a+b))) / (Fintype.card G : ℝ)^2 := by
  refine (first (smooth β) p (out z)).unique ?_
  exact (HasDerivAt.fun_sum (u:=Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun b _ => one_cost β hp hz a b).div_const _

omit [AddGroup G] in
theorem gate_along {β : ℝ} (hb : 0 < β) (p d : Param G) (a b : G) :
    HasDerivAt (fun t : ℝ => gate β (p+t • d) a b)
      (logistic β (p (0,a) + p (1,b)) * (d (0,a) + d (1,b))) 0 := by
  let f (i : Fin 3 × G) (t : ℝ) := (p + t • d) i
  have hc (i : Fin 3 × G) : HasDerivAt (f i) (d i) 0 := by
    simpa [f,PiLp.add_apply, PiLp.smul_apply] using
      ((hasDerivAt_id' (0:ℝ)).mul_const (d i)).const_add (p i)
  have hs := (hc (0,a)).add (hc (1,b))
  have ht := (soft_deriv hb (f (0,a) 0 + f (1,b) 0)).comp 0 hs
  simpa [Function.comp_def, f, gate] using ht

theorem mixed_hessian {β : ℝ} (hb : 0 < β) {p d : Param G} (hp : ConstOut p)
    (hd : Input d) {z : G → ℝ} (hz : ∑ c, z c = 0) :
    fderiv ℝ (fderiv ℝ (loss β)) p d (out z) =
      (∑ a, ∑ b, -(logistic β (p (0,a) + p (1,b)) *
        (d (0,a)+d (1,b)) * z (a+b))) / (Fintype.card G : ℝ)^2 := by
  have h := second (smooth β) p d (out z)
  simp_rw [fun t => output_gradient β (horizontal hp hd t) hz] at h
  refine h.unique ?_
  exact (HasDerivAt.fun_sum (u:=Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun b _ =>
      ((gate_along hb p d a b).mul_const (z (a+b))).neg).div_const _

end
end O92

#print axioms O92.input_hessian_zero
#print axioms O92.mixed_hessian
