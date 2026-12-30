import KSFullSigmaLift

namespace KSDegree
open Complex Filter Set Topology
noncomputable section

def cut (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if g z = 0 then deriv f z / deriv g z else f z / g z

theorem multCut {f g : ℂ → ℂ} (van : ∀ z, g z = 0 → f z = 0) (z : ℂ) :
    cut f g z * g z = f z := by
  by_cases e : g z = 0
  · rw [e,mul_zero,van z e]
  rw [cut,ite_eq_right e,div_mul_cancel₀ _ e]

theorem differCut {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (van : ∀ z, g z = 0 → f z = 0) (simpleG : ∀ z, g z = 0 → deriv g z ≠ 0) :
    Differentiable ℂ (cut f g) := by
  intro z
  by_cases hz : g z = 0
  · have nz : dslope g z z ≠ 0 := by rw [dslope_same];exact simpleG z hz
    have a := (((hf.differentiableOn.analyticOnNhd isOpen_univ z trivial).dslope z).div
      ((hg.differentiableOn.analyticOnNhd isOpen_univ z trivial).dslope z) nz).differentiableAt
    apply a.congr_of_eventuallyEq
    filter_upwards [(continuousAt_dslope_same.mpr (hg z)).eventually_ne nz] with y hy
    by_cases h : y = z
    · subst y; simp [cut,hz]
    have k := sub_smul_dslope g z y
    have m := sub_smul_dslope f z y
    rw [smul_eq_mul,hz,sub_zero] at k
    rw [smul_eq_mul,van _ hz,sub_zero] at m
    have v := sub_ne_zero.mpr h
    have u : g y ≠ 0 := by rw [←k];exact mul_ne_zero v hy
    rw [cut,ite_eq_right u,←m,←k]
    exact mul_div_mul_left _ _ v
  apply ((hf z).div (hg z) hz).congr_of_eventuallyEq
  filter_upwards [hg.continuous.continuousAt.eventually_ne hz] with y hy
  rw [cut,ite_eq_right hy]
  rfl

theorem cancelContinuous {a b g : ℂ → ℂ} (ca : Continuous a) (cb : Continuous b)
    (hg : Differentiable ℂ g) (ng : ∃ z, g z ≠ 0)
    (eq : ∀ z, a z * g z = b z * g z) (p : ℂ) : a p = b p := by
  obtain ⟨r,hr⟩ := ng
  have d := hg.differentiableOn.analyticOnNhd isOpen_univ
  have n : ∀ᶠ z in 𝓝[≠] p, g z ≠ 0 := by
    rcases (d p trivial).eventually_eq_zero_or_eventually_ne_zero with t|t
    · have h := AnalyticOnNhd.eq_of_eventuallyEq d analyticOnNhd_const t
      exact False.elim (hr (congrFun h r))
    exact t
  apply tendsto_nhds_unique_of_eventuallyEq (ca.continuousWithinAt (x:=p) (s:={p}ᶜ))
    (cb.continuousWithinAt (x:=p) (s:={p}ᶜ))
  filter_upwards [n] with z hz using mul_right_cancel₀ hz (eq z)

theorem cutMotion {a b f g : ℂ → ℂ} (u : ℂ) (ha : Continuous a)
    (hb : Continuous b) (hg : Differentiable ℂ g) (ng : ∃ z, g z ≠ 0)
    (fEq : ∀ z, f (z+u) = Complex.exp (a z)*f z)
    (gEq : ∀ z, g (z+u) = Complex.exp (b z)*g z)
    (van : ∀ z, g z = 0 → f z = 0) (cf : Continuous (cut f g)) (p : ℂ) :
    cut f g (p+u) = Complex.exp (a p-b p)*cut f g p := by
  apply cancelContinuous (a:=fun z => cut f g (z+u))
    (b:=fun z => Complex.exp (a z-b z)*cut f g z) (by fun_prop) (by fun_prop) hg ng _ p
  intro z
  apply mul_left_cancel₀ (Complex.exp_ne_zero (b z))
  rw [mul_left_comm,←gEq,multCut van,fEq,Complex.exp_sub,mul_assoc (_ / _),
    multCut van,←mul_assoc,mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

def divided {d e : ℤ} {f g : ℂ → ℂ} (s : Section d f) (t : Section e g)
    (nz : ∃ z, g z ≠ 0) (van : ∀ z, g z = 0 → f z = 0)
    (sg : ∀ z, g z = 0 → deriv g z ≠ 0) : Section (d-e) (cut f g) where
  entire := differCut s.entire t.entire van sg
  A := fun z => s.A z-t.A z
  B := fun z => s.B z-t.B z
  ac := s.ac.sub t.ac
  bc := s.bc.sub t.bc
  real := cutMotion 1 s.ac t.ac t.entire nz s.real t.real van
    (differCut s.entire t.entire van sg).continuous
  imag := cutMotion I s.bc t.bc t.entire nz s.imag t.imag van
    (differCut s.entire t.entire van sg).continuous
  degree z := by push_cast;linear_combination s.degree z - t.degree z

end
end KSDegree