import KSFullSigmaRemove

namespace KSDegree
open Complex Filter Set Topology
noncomputable section

def shiftLog (n : ℕ) (z : ℂ) :=
  n * (Real.pi * I) - c * (n*z + n*((n:ℂ)-1)/2*I)

theorem shiftStep (z : ℂ) (n : ℕ) :
    shiftLog (n+1) z = Real.pi*I-c*(z+n*I)+shiftLog n z := by
  simp only [shiftLog,Nat.cast_add,Nat.cast_one]
  ring

theorem shiftFormula (z : ℂ) (n : ℕ) :
    sigma (z+n*I) = Complex.exp (shiftLog n z)*sigma z := by
  induction n with
  | zero => simp [shiftLog]
  | succ n h =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,sigmaI,h,shiftStep,
      Complex.exp_add,Complex.exp_sub,Complex.exp_pi_mul_I,multiplier,e,mul_neg,Complex.exp_neg]
    ring

def block (k : ℕ) (a z : ℂ) := sigma (k*z-a)

def blockSection (k : ℕ) (a : ℂ) : Section ((k:ℤ)^2) (block k a) where
  entire := sigmaEntire.comp ((differentiable_id.const_mul _).sub_const _)
  A := fun _ => 0
  B := fun z => shiftLog k (k*z-a)
  ac := continuous_const
  bc := by unfold shiftLog;fun_prop
  real z := by
    rw [block,block,Complex.exp_zero,one_mul,show (k:ℂ)*(z+1)-a = k*z-a+k by ring]
    simpa using realMultiple (k:ℤ) ((k:ℂ)*z-a)
  imag z := by
    rw [block,block,show (k:ℂ)*(z+I)-a = k*z-a+k*I by ring,shiftFormula]
  degree z := by
    simp only [shiftLog,Int.cast_pow,Int.cast_natCast]
    ring

theorem blockSimple {k : ℕ} (hk : 0<k) (a z : ℂ) (h : block k a z = 0) :
    deriv (block k a) z ≠ 0 := by
  have b : HasDerivAt (fun w : ℂ => k*w-a) k z := by
    simpa using (((hasDerivAt_id' z).const_mul (k:ℂ)).sub_const a)
  have r := ((sigmaEntire _).hasDerivAt.comp z b).deriv
  change deriv (sigma ∘ (fun w : ℂ => k*w-a)) z ≠ 0
  rw [r]
  exact mul_ne_zero (simple _ h) (by exact_mod_cast hk.ne')

theorem blockLive {k : ℕ} (hk : 0<k) (a : ℂ) : ∃ z, block k a z ≠ 0 := by
  by_contra! h
  have e : block k a = fun _ => 0 := funext h
  have n := blockSimple hk a 0 (h 0)
  simp [e] at n

theorem blockZeros {d : ℤ} {f : ℂ → ℂ} (s : Section d f)
    (z : ℂ) (hz : f z = 0) : ∀ w, block 1 z w = 0 → f w = 0 := by
  intro w h
  obtain ⟨a,b,r⟩ := latticeRoot _ h
  rw [Nat.cast_one,one_mul] at r
  rw [show w = z+a+b*I by linear_combination r]
  exact s.vanishesAgain z hz a b

end
end KSDegree