import KSFullThetaSeed

namespace KSSeed
open Complex Finset
open scoped Matrix ContDiff
noncomputable section

def phase (n : ℤ) (z : ℂ) := Complex.exp (-Real.pi * I * (n^2 * I + 2*n*z))

theorem unit (n : ℤ) (z : ℂ) : phase n z ≠ 0 := Complex.exp_ne_zero _

theorem phaseZero (z : ℂ) : phase 0 z = 1 := by simp [phase]
theorem phaseOne (z : ℂ) : phase 1 z = phi z := by simp [phase,phi]

theorem phaseAdd (n m : ℤ) (z : ℂ) :
    phase (n+m) z = phase n (z+m*I) * phase m z := by
  rw [phase,phase,phase,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phasePeriod (n k : ℤ) (z : ℂ) :
    phase n (z+k) = phase n z := by
  have a : -↑Real.pi * I * ((n:ℂ)^2 * I + 2*n*(z+k)) =
      -↑Real.pi * I * ((n:ℂ)^2 * I + 2*n*z) + ((-(n*k):ℤ):ℂ) * (2*Real.pi*I) := by
    push_cast
    ring
  rw [phase,a,Complex.exp_add,exp_int_mul_two_pi_mul_I,mul_one,phase]

theorem shiftGeneral (n : ℤ) (z : ℂ) : theta (z+n*I) = phase n z * theta z := by
  induction n using Int.induction_on with
  | zero => simp [phaseZero]
  | succ n h =>
    rw [add_comm (n:ℤ) 1,phaseAdd,phaseOne]
    push_cast at h ⊢
    rw [add_mul,one_mul,add_comm I,←add_assoc,thetaShift,h,mul_assoc]
  | pred n h =>
    apply mul_left_cancel₀ (unit 1 (z+((-(n:ℤ)-1:ℤ):ℂ)*I))
    rw [←mul_assoc,←phaseAdd,show (1:ℤ) + (-n-1) = -n by ring,←h,phaseOne,←thetaShift]
    congr 1
    push_cast
    ring

def ladder : ℤ → ℂ → ℂ
  | .ofNat n,z => ∑ j ∈ range n, phase j z
  | .negSucc n,z => -∑ j ∈ range (n+1), phase (-(j:ℤ)-1) z

theorem ladderNext (n : ℤ) (z : ℂ) :
    ladder (n+1) z = ladder n z + phase n z := by
  rcases n with n|n
  · change (∑ j ∈ range (n+1), phase j z) = (∑ j ∈ range n, phase j z) + phase n z
    rw [sum_range_succ]
  cases n with
  | zero =>
    change (∑ j ∈ range 0, phase j z) = -(∑ j ∈ range 1, phase (-(j:ℤ)-1) z) + phase (-1) z
    simp
  | succ n =>
    change -(∑ j ∈ range (n+1), phase (-(j:ℤ)-1) z) =
     -(∑ j ∈ range (n+1+1), phase (-(j:ℤ)-1) z) + phase (.negSucc (n+1)) z
    rw [sum_range_succ _ (n+1),show Int.negSucc (n+1) = -((n+1:ℕ):ℤ)-1 by omega]
    abel

theorem ladderZero (z : ℂ) : ladder 0 z = 0 := by simp [ladder]
theorem ladderOne (z : ℂ) : ladder 1 z = 1 := by simp [ladder,phaseZero]

theorem ladderAdd (n m : ℤ) (z : ℂ) :
    ladder (n+m) z = ladder m z + ladder n (z+m*I) * phase m z := by
  induction n using Int.induction_on with
  | zero => simp [ladderZero]
  | succ n h =>
    rw [add_right_comm (n:ℤ) 1 m,ladderNext,ladderNext,h,phaseAdd]
    ring
  | pred n h =>
    have p := ladderNext (-n-1) (z+m*I)
    have q := ladderNext (-n-1+m) z
    rw [sub_add_cancel] at p
    rw [show -(n:ℤ)-1+m+1 = -n+m by ring,h,phaseAdd] at q
    rw [p] at q
    linear_combination -q

theorem ladderPeriod (n k : ℤ) (z : ℂ) : ladder n (z+k) = ladder n z := by
  cases n <;> simp only [ladder,phasePeriod]

end
end KSSeed
