module

public import ARealIndex.SimpleCrossing

@[expose] public section

namespace MultiplicationBudget.ARealIndex
open AQuadric Set
noncomputable section

theorem simple_of_boundary (f : ℝ → ℝ → ℝ) (r R : ℝ) (hR : 0 < R)
    (hsmooth : ContDiff ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2))
    (hroot : f r 0=0) (hderiv : dx f r 0 ≠ 0) :
    ∃ ε η : ℝ, 0 < ε ∧ ε < R ∧ 0 < η ∧
      ∀ z, |z| < η →
        (∃! x : ℝ, x ∈ Ioo (r-ε) (r+ε) ∧ radial f x z=0) ∧
        ∀ x ∈ Ioo (r-ε) (r+ε),
          0 < dx f r 0*dx (radial f) x z ∧ 0 < dx f r 0*dx f x z := by
  let H : ℝ → ℝ → ℝ := fun z x => radial f x z
  let J : ℝ → ℝ → ℝ := fun z x => dx f x z
  have hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) := hsmooth.of_le (by norm_num)
  obtain ⟨hdx,hdz⟩ := smooth_partials f hsmooth
  have hrad : ContDiff ℝ 1 (fun p : ℝ × ℝ => radial f p.1 p.2) := by
    unfold radial; fun_prop
  have hswap : ContDiff ℝ 1 (fun p : ℝ × ℝ => (p.2,p.1)) := by fun_prop
  have hH : ContDiff ℝ 1 (fun p : ℝ × ℝ => H p.1 p.2) := hrad.comp hswap
  have hJ : Continuous (fun p : ℝ × ℝ => J p.1 p.2) := (hdx.comp hswap).continuous
  have hH0 : H 0 r = 0 := by simp [H,radial,hroot]
  have hrderiv : dx (radial f) r 0=4*dx f r 0 := by
    unfold dx
    rw [show (fun x => radial f x 0) = fun x => 4*f x 0 by funext x; simp [radial]]
    have hp : DifferentiableAt ℝ (fun x : ℝ => (x,(0:ℝ))) r := by fun_prop
    have HD : DifferentiableAt ℝ (fun x => f x 0) r :=
      by
        have Hderiv := (hf.differentiable (by norm_num) (r,(0:ℝ))).comp r hp
        simpa [Function.comp_def] using Hderiv
    exact (HD.hasDerivAt.const_mul 4).deriv
  have hs : 0 < dx f r 0*dz H 0 r := by
    change 0 < dx f r 0*dx (radial f) r 0
    rw [hrderiv]
    nlinarith [sq_pos_of_ne_zero hderiv]
  have ht : 0 < dx f r 0*J 0 r := by exact mul_self_pos.mpr hderiv
  exact local_simple H J (dx f r 0) r R hderiv hR hH hJ hH0 hs ht

theorem poly_two_simple (a b k : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hk : k ≠ 0) :
    deriv (fun x => x^3*(x-a)*(x-b)*k) a ≠ 0 ∧
    deriv (fun x => x^3*(x-a)*(x-b)*k) b ≠ 0 := by
  have H (x : ℝ) : HasDerivAt (fun x => x^3*(x-a)*(x-b)*k)
      ((3*x^2*(x-a)*(x-b)+x^3*(x-b)+x^3*(x-a))*k) x := by
    have D := ((((hasDerivAt_id x).pow 3).mul ((hasDerivAt_id x).sub_const a)).mul
      ((hasDerivAt_id x).sub_const b)).mul_const k
    convert D using 1
    all_goals norm_num [id_eq,Pi.mul_apply,Pi.pow_apply]
    ring_nf
    simp
  constructor
  · rw [(H a).deriv]
    simp only [sub_self,mul_zero,zero_mul,zero_add,add_zero]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (sub_ne_zero.mpr hab)) hk
  · rw [(H b).deriv]
    simp only [sub_self,mul_zero,zero_add,add_zero]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hb) (sub_ne_zero.mpr hab.symm)) hk

variable (d : Input ℝ)

def simpleA : ℝ := d.p/d.T
def simpleB : ℝ := 2/d.q

theorem distinct_simple (h : d.General) :
    simpleA d ≠ 0 ∧ simpleB d ≠ 0 ∧ simpleA d ≠ simpleB d := by
  refine ⟨div_ne_zero h.p h.t,div_ne_zero (by norm_num) h.q,?_⟩
  intro H
  exact h.sep ((div_eq_div_iff h.t h.q).mp H)

theorem boundaryW_factors (h : d.General) (x : ℝ) :
    chartW d x 0 = x^3*(x-simpleA d)*(x-simpleB d)*(d.q*d.T/2) := by
  rw [boundaryW_eq]
  unfold boundaryW simpleA simpleB
  field_simp [h.t,h.q]
  ring

theorem actual_simple_roots (h : d.General) :
    chartW d (simpleA d) 0=0 ∧ chartW d (simpleB d) 0=0 ∧
    dx (chartW d) (simpleA d) 0 ≠ 0 ∧ dx (chartW d) (simpleB d) 0 ≠ 0 := by
  obtain ⟨ha,hb,hab⟩ := distinct_simple d h
  have hk : d.q*d.T/2 ≠ 0 := div_ne_zero (mul_ne_zero h.q h.t) (by norm_num)
  refine ⟨by rw [boundaryW_factors d h]; ring,by rw [boundaryW_factors d h]; ring,?_⟩
  unfold dx
  rw [show (fun x => chartW d x 0) = (fun x => x^3*(x-simpleA d)*(x-simpleB d)*(d.q*d.T/2))
    from funext (boundaryW_factors d h)]
  exact poly_two_simple _ _ _ ha hb hab hk

set_option maxRecDepth 4096 in
theorem chartW_smooth_two : ContDiff ℝ 2 (fun p : ℝ × ℝ => chartW d p.1 p.2) := by
  unfold chartW other Input.homogeneous Input.quart Input.cubic Input.quadratic Input.linear
  fun_prop

theorem actual_simple_crossings (h : d.General) (R : ℝ) (hR : 0 < R) :
    ∀ r ∈ ({simpleA d,simpleB d} : Set ℝ),
      ∃ ε η : ℝ, 0 < ε ∧ ε < R ∧ 0 < η ∧
        ∀ z, |z| < η →
          (∃! x : ℝ, x ∈ Ioo (r-ε) (r+ε) ∧ radial (chartW d) x z=0) ∧
          ∀ x ∈ Ioo (r-ε) (r+ε),
            0 < dx (chartW d) r 0*dx (radial (chartW d)) x z ∧
            0 < dx (chartW d) r 0*dx (chartW d) x z := by
  obtain ⟨ha,hb,hda,hdb⟩ := actual_simple_roots d h
  intro r hr
  simp only [mem_insert_iff,mem_singleton_iff] at hr
  rcases hr with rfl|rfl
  · exact simple_of_boundary _ _ R hR (chartW_smooth_two d) ha hda
  · exact simple_of_boundary _ _ R hR (chartW_smooth_two d) hb hdb

end
end MultiplicationBudget.ARealIndex
