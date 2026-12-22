module

public import StructureCompetition.BinaryForms.RootMass

/-! A directional derivative loses at most one order at each root, and no order at its projective pole. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open scoped ContDiff
variable {d n : ℕ} {q t s : ℝ} {f : ℝ → ℝ}

/-- Differentiation in the direction perpendicular to (cos q, sin q). -/
def sweep (d : ℕ) (q : ℝ) (f : ℝ → ℝ) :=
  (fun t => (d:ℝ)*sin (t-q))*f+(fun t => cos (t-q))*deriv f

theorem sweep_apply (d : ℕ) (q t : ℝ) (f : ℝ → ℝ) :
    sweep d q f t=(d:ℝ)*sin (t-q)*f t + cos (t-q)*deriv f t := rfl

theorem Vanishes.sweep (h : Vanishes f t n) (hf : ContDiff ℝ ∞ f) (d : ℕ) (q : ℝ) :
    Vanishes (BinaryForms.sweep d q f) t (n-1) := by
  have ha : ContDiff ℝ ∞ (fun x => (d:ℝ)*sin (x-q)) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun x => cos (x-q)) := by fun_prop
  have hh := (contDiff_infty_iff_deriv.mp hf).2
  exact ((h.weaken (Nat.sub_le n 1)).mul_left ha hf).add
    (h.derivative.mul_left hb hh) (ha.mul hf) (hb.mul hh)

theorem Vanishes.pole (h : Vanishes f t n) (hf : ContDiff ℝ ∞ f) (he : cos (t-q)=0)
    (d : ℕ) : Vanishes (BinaryForms.sweep d q f) t n := by
  cases n with
  | zero => trivial
  | succ n =>
    have ha : ContDiff ℝ ∞ (fun x => (d:ℝ)*sin (x-q)) := by fun_prop
    have hb : ContDiff ℝ ∞ (fun x => cos (x-q)) := by fun_prop
    have hh := (contDiff_infty_iff_deriv.mp hf).2
    exact (h.mul_left ha hf).add (Vanishes.mul_zero h.2 he hb hh) (ha.mul hf) (hb.mul hh)

theorem sweep_quotient {x : ℝ} (hf : DifferentiableAt ℝ f x) (d : ℕ)
    (hx : cos (x-q)≠0) :
    HasDerivAt (fun t => f t / cos (t-q)^(d+1))
      (sweep (d+1) q f x / cos (x-q)^(d+2)) x := by
  have hc : HasDerivAt (fun z => cos (z-q)) (-sin (x-q)) x := by
    simpa using ((hasDerivAt_id' x).sub_const q).cos
  have h := hf.hasDerivAt.div (hc.pow (d+1)) (pow_ne_zero _ hx)
  convert h using 1
  rw [sweep_apply]
  simp only [Pi.pow_apply,Nat.succ_sub_one,pow_succ]
  field_simp
  ring

theorem sweep_between (hf : Differentiable ℝ f) (d : ℕ) (hst : s<t)
    (hs : q-π/2<s) (ht : t<q-π/2+π) (ha : f s=0) (hb : f t=0) :
    ∃ z∈Ioo s t, sweep (d+1) q f z=0 := by
  have hc (x) (hx : x∈Icc s t) : cos (x-q)≠0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith only [hs,hx.1],by linarith only [ht,hx.2]⟩).ne'
  let g (x : ℝ) := f x / cos (x-q)^(d+1)
  have hu : ContinuousOn g (Icc s t) := fun x hx =>
    (sweep_quotient (hf x) d (hc x hx)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_zero hst hu (by simp [g,ha,hb])
  have nz := hc z (Set.Ioo_subset_Icc_self hz)
  rw [(sweep_quotient (hf z) d nz).deriv] at he
  exact ⟨z,hz,(div_eq_zero_iff.mp he).resolve_right (pow_ne_zero _ nz)⟩

end
end StructureCompetition.BinaryForms
