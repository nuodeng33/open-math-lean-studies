import KSFullSigmaProduct
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace KSDegree
open Complex Filter Set
noncomputable section

theorem firstReal (z : ℂ) : first (z+1) = first z := by
  have h : e 1 = 1 := by simpa using eInt 1
  simp [first,term,eAdd,h]

theorem firstI : first I ≠ 0 := by
  intro h
  obtain ⟨n,a,t⟩ := root I h
  have m := congrArg Complex.im t
  simp at m
  linarith [show (0:ℝ) ≤ n by positivity]

def sigma (z : ℂ) := first z * first (-z+I)
def multiplier (z : ℂ) := -e (-z)

theorem multUnit (z : ℂ) : multiplier z ≠ 0 := neg_ne_zero.mpr (eUnit _)

theorem sigmaEntire : Differentiable ℂ sigma :=
  firstEntire.mul (firstEntire.comp (differentiable_id.neg.add_const _))

theorem sigmaReal (z : ℂ) : sigma (z+1) = sigma z := by
  rw [sigma,sigma,firstReal,show -(z+1)+I = -z+I-1 by ring]
  have a := firstReal (-z+I-1)
  rw [sub_add_cancel] at a
  rw [a]

theorem sigmaI (z : ℂ) : sigma (z+I) = multiplier z * sigma z := by
  rw [sigma,show -(z+I)+I = -z by ring,split (-z),sigma,split z,multiplier]
  have a : e (-z)*e z = 1 := by rw [←eAdd,neg_add_cancel];simp [e]
  linear_combination -(first (z+I)*first (-z+I))*a

theorem sigmaZero : sigma 0 = 0 := by
  rw [sigma,split 0]
  simp [e]

theorem simpleZero : deriv sigma 0 ≠ 0 := by
  let F := fun z => first (z+I)*first (-z+I)
  have t : sigma = fun z => (1-e z)*F z := by
    funext z
    rw [sigma,split z,mul_assoc]
  have r : Differentiable ℂ F :=
    (firstEntire.comp (differentiable_id.add_const _)).mul
      (firstEntire.comp (differentiable_id.neg.add_const _))
  have s : HasDerivAt e (Complex.exp (c*0) * c) 0 :=
    by
      have m := ((hasDerivAt_id' (0:ℂ)).const_mul c).cexp
      rw [mul_one] at m
      exact m
  have d := (((hasDerivAt_const (0:ℂ) (1:ℂ)).sub s).mul (r 0).hasDerivAt).deriv
  rw [t]
  change deriv (((fun _ : ℂ => (1:ℂ))-e)*F) 0 ≠ 0
  rw [d]
  simp [F,e,nz,firstI]

theorem latticeRoot (z : ℂ) (h : sigma z = 0) : ∃ a b : ℤ, z = a+b*I := by
  rcases mul_eq_zero.mp h with u|u
  · obtain ⟨n,a,k⟩ := root z u
    refine ⟨a,-(n:ℤ),?_⟩
    push_cast
    linear_combination k
  obtain ⟨n,a,k⟩ := root (-z+I) u
  refine ⟨-a,(n:ℤ)+1,?_⟩
  push_cast
  linear_combination -k

theorem realMultiple (a : ℤ) (z : ℂ) : sigma (z+a) = sigma z := by
  have h : Function.Periodic sigma 1 := sigmaReal
  simpa only [zsmul_eq_mul,mul_one] using h.zsmul a z

theorem rootTransport (z : ℂ) : (sigma (z+I) = 0 ∧ deriv sigma (z+I) ≠ 0) ↔
    (sigma z = 0 ∧ deriv sigma z ≠ 0) := by
  have h : Differentiable ℂ multiplier := by unfold multiplier e;fun_prop
  have a := deriv_comp_add_const sigma I z
  have b := (((h z).hasDerivAt).mul (sigmaEntire z).hasDerivAt).deriv
  have p : (fun t => sigma (t+I)) = multiplier * sigma := funext sigmaI
  rw [p,b] at a
  by_cases s : sigma z = 0
  · simp [sigmaI,s,←a,multUnit]
  simp [sigmaI,s,multUnit]

theorem allRoots (a b : ℤ) : sigma (a+b*I) = 0 ∧ deriv sigma (a+b*I) ≠ 0 := by
  induction b using Int.induction_on with
  | zero =>
    have h := deriv_comp_add_const sigma (a:ℂ) 0
    rw [show (fun z => sigma (z+a)) = sigma from funext (realMultiple a),zero_add] at h
    have k := realMultiple a 0
    simp only [zero_add,sigmaZero] at k
    rw [Int.cast_zero,zero_mul,add_zero,←h,k]
    exact ⟨rfl,simpleZero⟩
  | succ n h =>
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul,←add_assoc,rootTransport]
    exact h
  | pred n h =>
    rw [←rootTransport,Int.cast_sub,Int.cast_one,sub_mul,one_mul,←add_sub_assoc,sub_add_cancel]
    exact h

theorem simple (z : ℂ) (h : sigma z = 0) : deriv sigma z ≠ 0 := by
  obtain ⟨a,b,rfl⟩ := latticeRoot z h
  exact (allRoots a b).2

end
end KSDegree