module

public import ARealIndex.Exhaustion

@[expose] public section

namespace MultiplicationBudget.ARealIndex
open AQuadric
noncomputable section

variable (d : Input ℝ)

def boundaryU (x : ℝ) : ℝ :=
  d.q-(d.p*d.q/2+d.T)*x+d.p*d.T*x^2/2

def boundaryW (x : ℝ) : ℝ :=
  d.p-(d.p*d.q/2+d.T)*x+d.q*d.T*x^2/2

theorem boundaryU_eq (x : ℝ) : chartU d x 0=x^3*boundaryU d x := by
  unfold chartU boundaryU other Input.homogeneous Input.quart
  ring

theorem boundaryW_eq (x : ℝ) : chartW d x 0=x^3*boundaryW d x := by
  unfold chartW boundaryW other Input.homogeneous Input.quart
  ring

set_option maxRecDepth 4096 in
theorem chartU_smooth : ContDiff ℝ 1 (fun p : ℝ × ℝ => chartU d p.1 p.2) := by
  unfold chartU other Input.homogeneous Input.quart Input.cubic Input.quadratic Input.linear
  fun_prop

set_option maxRecDepth 4096 in
theorem chartW_smooth : ContDiff ℝ 1 (fun p : ℝ × ℝ => chartW d p.1 p.2) := by
  unfold chartW other Input.homogeneous Input.quart Input.cubic Input.quadratic Input.linear
  fun_prop

theorem exhaust_U (h : d.General) :
    ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧
      ∀ t, t ≠ 0 → |t| < δ →
        (∃! x : ℝ, |x| < a ∧ radial (chartU d) x (t^3)=0) ∧
        ∀ x, |x| < a → radial (chartU d) x (t^3)=0 →
          0 < d.q*dx (radial (chartU d)) x (t^3) ∧ 0 < d.q*dx (chartU d) x (t^3) :=
  exhaust_axial _ _ (boundaryU d) d.q d.axis h.q (mul_ne_zero h.k h.axis)
    (chartU_smooth d) (smooth_scaledU d) (by unfold boundaryU; fun_prop)
    (by simpa [boundaryU] using h.q) (boundaryU_eq d) (scaledU_eq d)
    (radial_zero_U d) (derivative_zero_U d)

theorem exhaust_W (h : d.General) :
    ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧
      ∀ t, t ≠ 0 → |t| < δ →
        (∃! x : ℝ, |x| < a ∧ radial (chartW d) x (t^3)=0) ∧
        ∀ x, |x| < a → radial (chartW d) x (t^3)=0 →
          0 < d.p*dx (radial (chartW d)) x (t^3) ∧ 0 < d.p*dx (chartW d) x (t^3) :=
  exhaust_axial _ _ (boundaryW d) d.p d.κ h.p h.k
    (chartW_smooth d) (smooth_scaledW d) (by unfold boundaryW; fun_prop)
    (by simpa [boundaryW] using h.p) (boundaryW_eq d) (scaledW_eq d)
    (radial_zero_W d) (derivative_zero_W d)

-- Return to the original signed z coordinate: no restriction to a subsequence
-- or to one of the two opposite directions.
theorem exhaust_signed_z (f : ℝ → ℝ → ℝ) (c : ℝ)
    (h : ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧
      ∀ t, t ≠ 0 → |t| < δ →
        (∃! x : ℝ, |x| < a ∧ radial f x (t^3)=0) ∧
        ∀ x, |x| < a → radial f x (t^3)=0 →
          0 < c*dx (radial f) x (t^3) ∧ 0 < c*dx f x (t^3)) :
    ∃ a η : ℝ, 0 < a ∧ 0 < η ∧
      ∀ z, z ≠ 0 → |z| < η →
        (∃! x : ℝ, |x| < a ∧ radial f x z=0) ∧
        ∀ x, |x| < a → radial f x z=0 →
          0 < c*dx (radial f) x z ∧ 0 < c*dx f x z := by
  obtain ⟨a,δ,ha,hδ,H⟩ := h
  refine ⟨a,δ^3,ha,pow_pos hδ _,?_⟩
  intro z hz hsmall
  obtain ⟨t,ht⟩ := cube_surjective z
  have htne : t ≠ 0 := by intro hzero; simp [hzero] at ht; exact hz ht.symm
  have htsmall : |t| < δ := by
    have HH : |t|^3 < δ^3 := by rwa [← abs_pow,ht]
    exact (show Odd (3:ℕ) by decide).pow_lt_pow.mp HH
  simpa only [ht] using H t htne htsmall

theorem actual_U (h : d.General) :
    ∃ a η : ℝ, 0 < a ∧ 0 < η ∧
      ∀ z, z ≠ 0 → |z| < η →
        (∃! x : ℝ, |x| < a ∧ radial (chartU d) x z=0) ∧
        ∀ x, |x| < a → radial (chartU d) x z=0 →
          0 < d.q*dx (radial (chartU d)) x z ∧ 0 < d.q*dx (chartU d) x z :=
  exhaust_signed_z _ _ (exhaust_U d h)

theorem actual_W (h : d.General) :
    ∃ a η : ℝ, 0 < a ∧ 0 < η ∧
      ∀ z, z ≠ 0 → |z| < η →
        (∃! x : ℝ, |x| < a ∧ radial (chartW d) x z=0) ∧
        ∀ x, |x| < a → radial (chartW d) x z=0 →
          0 < d.p*dx (radial (chartW d)) x z ∧ 0 < d.p*dx (chartW d) x z :=
  exhaust_signed_z _ _ (exhaust_W d h)

end
end MultiplicationBudget.ARealIndex
