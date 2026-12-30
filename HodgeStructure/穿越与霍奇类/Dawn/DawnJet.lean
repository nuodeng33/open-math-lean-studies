import CrestPeel
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Derivative

namespace LocalArity
open Polynomial Finset
noncomputable section

def twoJets (s a b : ℤ) := ∃ m l : ℤ, a = 9*m ∧ b = s*m + 9*l

theorem span_two (x y v : ℤ[X]) :
    v ∈ pair x y ↔ ∃ a b : ℤ[X], v = x*a+y*b := by
  rw [pair,Submodule.mem_sup]
  simp only [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z,⟨a,rfl⟩,w,⟨b,rfl⟩,rfl⟩
    exact ⟨a,b,rfl⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨_,dvd_mul_right _ _,_,dvd_mul_right _ _,rfl⟩

theorem jet (s a b : ℤ) :
    C a-C b*(X+1) ∈ pair ((X+1)^2) (9-C s*(X+1)) ↔ twoJets s a b := by
  rw [span_two]
  constructor
  · rintro ⟨p,q,h⟩
    refine ⟨eval (-1) q,-eval (-1) (derivative q),?_,?_⟩
    · have hz := congrArg (eval (-1:ℤ)) h
      simpa using hz
    · have hz := congrArg (fun f => eval (-1:ℤ) (derivative f)) h
      simp [derivative_mul,derivative_pow] at hz
      linarith
  · rintro ⟨m,l,rfl,rfl⟩
    refine ⟨-(C s*C l),C m-C l*(X+1),?_⟩
    rw [map_add,map_mul,map_mul,map_mul,map_ofNat]
    ring

end
end LocalArity
