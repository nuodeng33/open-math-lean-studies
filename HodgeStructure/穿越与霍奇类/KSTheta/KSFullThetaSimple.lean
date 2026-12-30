import KSFullThetaTrace
import Mathlib.Analysis.Complex.Liouville

namespace KSSeed
open Complex Finset Set Bornology Filter Topology
open scoped ContDiff
noncomputable section

theorem compactSquare (n : ℕ) :
    IsCompact (Set.image (fun p : ℝ × ℝ => (p.1:ℂ)+p.2*I)
       (Set.Icc (0:ℝ) n ×ˢ Set.Icc (0:ℝ) n)) :=
  (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

theorem reduce (n : ℕ) (hn : 0<n) (x : ℝ) :
    ∃ k : ℤ, x + k*n ∈ Set.Icc (0:ℝ) n := by
  have h : (0:ℝ)<n := by exact_mod_cast hn
  have a := (le_div_iff₀ h).mp (Int.floor_le (x/n))
  have b := (div_lt_iff₀ h).mp (Int.lt_floor_add_one (x/n))
  refine ⟨-⌊x/n⌋,?_⟩
  push_cast
  exact ⟨by linarith,by linarith⟩

theorem constant (n : ℕ) (hn : 0 < n) {f : ℂ → ℂ} (h : Differentiable ℂ f)
    (p : ∀ z, f (z+n) = f z) (q : ∀ z, f (z+n*I)=f z) (v w : ℂ) :
    f v=f w := by
  apply h.apply_eq_apply_of_bounded _ v w
  apply ((compactSquare n).image h.continuous).isBounded.subset
  rintro _ ⟨z,rfl⟩
  have a : Function.Periodic f (n:ℂ) := p
  have b : Function.Periodic f ((n:ℂ)*I) := q
  obtain ⟨r,hr⟩ := reduce n hn z.re
  obtain ⟨s,hs⟩ := reduce n hn z.im
  refine ⟨z + r • (n:ℂ) + s • ((n:ℂ)*I),?_,(b.zsmul s _).trans (a.zsmul r z)⟩
  refine ⟨(z.re+r*n,z.im+s*n),⟨hr,hs⟩,?_⟩
  simp only [zsmul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast,
    Complex.ofReal_natCast]
  linear_combination Complex.re_add_im z

theorem vanishingTheta : ∃ z, theta z = 0 := by
  let z := (1+I)/2
  have t : phi (-z) = -1 := by
    rw [phi,show -↑Real.pi * I * (I + 2 * -z) = ↑Real.pi * I by unfold z; ring]
    exact Complex.exp_pi_mul_I
  have k := thetaShift (-z)
  rw [t,thetaEven,show -z+I = z-1 by unfold z; ring,
     show theta (z-1) = theta z by simpa using (thetaPeriod (z-1)).symm] at k
  refine ⟨z,?_⟩
  rw [neg_one_mul] at k
  exact (mul_eq_zero.mp (show (2:ℂ)*theta z = 0 by linear_combination k)).resolve_left two_ne_zero

theorem shiftNat (n : ℕ) (z : ℂ) : theta (z+n*I) = phase n z * theta z := by
  simpa only [Int.cast_natCast] using shiftGeneral n z

theorem negativeKills (n : ℕ) (hn : 0 < n) {f : ℂ → ℂ} (h : Differentiable ℂ f)
    (p : ∀ z, f (z+n) = f z) (q : ∀ z, phase n z * f (z+n*I)=f z) :
    ∀ z, f z = 0 := by
  obtain ⟨u,a⟩ := nonzero
  obtain ⟨v,b⟩ := vanishingTheta
  have m : Differentiable ℂ (fun z => theta z * f z) := thetaEntire.mul h
  have k (z : ℂ) : theta z * f z = 0 := by
    have w := constant n hn m
      (fun y => by rw [p,show theta (y+n) = theta y by simpa using thetaReal n y])
      (fun y => by rw [shiftNat,mul_comm (phase n y),mul_assoc,q]) z v
    simpa only [b,zero_mul] using w
  have d : f =ᶠ[𝓝 u] (fun _ => 0) := by
    filter_upwards [thetaEntire.continuous.continuousAt.eventually_ne a] with t ht
    exact (mul_eq_zero.mp (k t)).resolve_left ht
  have e := AnalyticOnNhd.eq_of_eventuallyEq (h.differentiableOn.analyticOnNhd isOpen_univ) analyticOnNhd_const d
  exact fun z => congrFun e z

end
end KSSeed
