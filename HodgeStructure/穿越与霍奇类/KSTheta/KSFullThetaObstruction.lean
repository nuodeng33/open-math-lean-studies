import KSFullThetaSquare

namespace KSSeed
open Complex MeasureTheory
noncomputable section

theorem nonzero : ∃ z, theta z ≠ 0 := by
  by_contra! p
  have k := thetaMean
  simp [p] at k

theorem periodicShift {g : ℂ → ℂ} (h : Differentiable ℂ g)
    (p : ∀ z, g (z+1) = g z) :
    (∫ x : ℝ in 0..1, g (x+I)) = ∫ x : ℝ in 0..1, g x := by
  have q := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0 (1+I)
    h.differentiableOn
  have m (z : ℂ) : g (1+z)=g z := by rw [add_comm,p]
  simp only [Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,Complex.add_re,
    Complex.add_im,Complex.I_re,Complex.I_im,zero_add,add_zero,Complex.ofReal_one,
    Complex.ofReal_zero,zero_mul,one_mul,m,add_sub_cancel_right,sub_eq_zero] at q
  exact q.symm

theorem forbidden {g : ℂ → ℂ} (h : Differentiable ℂ g)
    (p : ∀ z, g (z+1) = g z) (c : ℂ) (f : ∀ z, g (z+I) = g z + c*theta z) :
    c = 0 := by
  have a : Continuous (fun x : ℝ => g x) := h.continuous.comp Complex.continuous_ofReal
  have b : Continuous (fun x : ℝ => c*theta x) :=
    continuous_const.mul (thetaEntire.continuous.comp Complex.continuous_ofReal)
  have k := periodicShift h p
  simp_rw [f] at k
  rw [intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,thetaMean,mul_one] at k
  exact add_eq_left.mp k

theorem noSplit {f : ℂ → ℂ → ℂ} (h : ∀ u, Differentiable ℂ (f u))
    (p : ∀ u z, f u (z+1)=f u z)
    (e : ∀ u z, phi z * f u (z+I) = f u z + theta u) : False := by
  obtain ⟨u,a⟩ := nonzero
  have m : Differentiable ℂ (fun z => theta z * f u z) := thetaEntire.mul (h u)
  apply a
  apply forbidden m (fun z => by rw [thetaPeriod,p])
  intro z
  rw [thetaShift,mul_comm (phi z),mul_assoc,e]
  ring

end
end KSSeed
