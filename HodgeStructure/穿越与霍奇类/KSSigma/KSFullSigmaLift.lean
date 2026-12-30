import KSFullSigmaZeros
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

namespace KSDegree
open Complex Filter Set
noncomputable section

theorem logarithm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℂ) (hc : Continuous f) (h : ∀ z, f z ≠ 0) :
    ∃ g : X → ℂ, Continuous g ∧ ∀ z, Complex.exp (g z) = f z := by
  obtain ⟨g,⟨_,eg⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨f,hc⟩ (a₀:=0) (e₀:=Complex.log (f 0)) (Complex.exp_log (h 0)) h
  exact ⟨g,g.continuous,congrFun eg⟩

theorem sameLogGap {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (g : X → ℂ) (hc : Continuous g) (h : ∀ z, Complex.exp (g z) = 1) (a b : X) :
    g a = g b :=
  Complex.isCoveringMap_exp.const_of_comp hc
    (fun i j => Subtype.ext ((h i).trans (h j).symm)) a b

structure Section (d : ℤ) (f : ℂ → ℂ) where
  entire : Differentiable ℂ f
  A : ℂ → ℂ
  B : ℂ → ℂ
  ac : Continuous A
  bc : Continuous B
  real : ∀ z, f (z+1) = Complex.exp (A z) * f z
  imag : ∀ z, f (z+I) = Complex.exp (B z) * f z
  degree : ∀ z, A (z+I)-A z-(B (z+1)-B z) = c*d

namespace Section
variable {d : ℤ} {f : ℂ → ℂ} (s : Section d f)

theorem logShift (g L : ℂ → ℂ) (hg : Continuous g) (hL : Continuous L)
    (e : ∀ z, Complex.exp (g z) = f z) (a : ℂ)
    (h : ∀ z, f (z+a) = Complex.exp (L z) * f z) (x y : ℂ) :
    g (x+a)-L x-g x = g (y+a)-L y-g y := by
  apply sameLogGap (fun z => g (z+a)-L z-g z) (by fun_prop)
  intro z
  rw [Complex.exp_sub,Complex.exp_sub,e,e,h,mul_div_cancel_left₀ _ (Complex.exp_ne_zero _),
      div_self (by rw [←e];exact Complex.exp_ne_zero _)]

include s

theorem nowhere (hf : ∀ z, f z ≠ 0) : d = 0 := by
  obtain ⟨g,hg,e⟩ := logarithm f s.entire.continuous hf
  have a := logShift g s.A hg s.ac e 1 s.real I 0
  have b := logShift g s.B hg s.bc e I s.imag 1 0
  have t := s.degree 0
  rw [add_comm I 1,zero_add] at a
  rw [zero_add] at b
  rw [zero_add,zero_add] at t
  have p : c*d = 0 := by linear_combination b-a-t
  exact_mod_cast (mul_eq_zero.mp p).resolve_left nz

theorem vanishesAgain (z : ℂ) (h : f z = 0) (a b : ℤ) :
    f (z+a+b*I) = 0 := by
  have j : f (z+a) = 0 := by
    induction a using Int.induction_on with
    | zero => simpa
    | succ n e => rw [Int.cast_add,Int.cast_one,←add_assoc,s.real,e,mul_zero]
    | pred n e =>
      have k := s.real (z+((-(n:ℤ)-1:ℤ):ℂ))
      rw [Int.cast_sub,Int.cast_one,←add_sub_assoc,sub_add_cancel,e] at k
      rw [Int.cast_sub,Int.cast_one,←add_sub_assoc]
      exact (mul_eq_zero.mp k.symm).resolve_left (Complex.exp_ne_zero _)
  induction b using Int.induction_on with
  | zero => simpa
  | succ n e => rw [Int.cast_add,Int.cast_one,add_mul,one_mul,←add_assoc,s.imag,e,mul_zero]
  | pred n e =>
    have k := s.imag (z+a+((-(n:ℤ)-1:ℤ):ℂ)*I)
    rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul,←add_sub_assoc,sub_add_cancel,e] at k
    rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul,←add_sub_assoc]
    exact (mul_eq_zero.mp k.symm).resolve_left (Complex.exp_ne_zero _)

end Section
end
end KSDegree