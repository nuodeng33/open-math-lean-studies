import KSFullYoneda
import Mathlib.LinearAlgebra.Matrix.Trace

namespace KSLocal
open KSKoszul
variable {T I R : Type*} [AddCommGroup T] [Fintype I] [DecidableEq I] [CommRing R]

def outer (A B : PairBox I R) : FourBox I R := fun i j k l => A i k * B j l

omit [DecidableEq I] in
theorem capLeft (A B : PairBox I R) : cap₂ (outer A B) = A * B := by
  ext i j
  rfl

omit [DecidableEq I] in
theorem capRight (A B : PairBox I R) : cap₃ (outer A B) = B * A := by
  ext i j
  rw [cap₃,Matrix.of_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- In the chosen local frames, θ(x) maps the fibre at -x to the
fibre at x. Nothing requires θ(x) to be trivial at a fixed point. -/
structure Reflection (T I R : Type*) [AddCommGroup T] [Fintype I] [DecidableEq I]
    [CommRing R] where
  θ : T → PairBox I R
  coherence : ∀ x, θ x * θ (-x) = 1

namespace Reflection
variable (L : Reflection T I R)

theorem inverse (x : T) : L.θ (-x) * L.θ x = 1 := by
  simpa using L.coherence (-x)

def first₁ (v : Chart T) (F : PairBox I R) := outer F (L.θ v.w)
def first₄ (G : PairBox I R) := outer (1:PairBox I R) G

def second₁ (v : Chart T) (F : PairBox I R) := outer 1 (F * L.θ v.a)
def second₄ (v : Chart T) (G : PairBox I R) := outer (G * L.θ v.b) (L.θ v.d)

def third (v : Chart T) (P : FourBox I R) := L.θ v.w * cap₃ P * L.θ (-v.a)

theorem cross₁₂ (v : Chart T) (h : v.meets 0) (F : PairBox I R) :
    cap₂ (L.first₁ v F) = cap₂ (L.second₁ v F) ∧
    cap₂ (L.first₁ v F) = F * L.θ v.w := by
  have q := (v.h₂ h.2).1
  rw [first₁,second₁,capLeft,capLeft,one_mul,q]
  exact ⟨rfl,rfl⟩

theorem cross₁₃ (v : Chart T) (_h : v.meets 1) (F : PairBox I R) :
    cap₃ (L.first₁ v F) = L.third v (L.second₁ v F) ∧
    cap₃ (L.first₁ v F) = L.θ v.w * F := by
  rw [first₁,second₁,third,capRight,capRight,mul_one,
    Matrix.mul_assoc,Matrix.mul_assoc,L.coherence,mul_one]
  exact ⟨rfl,rfl⟩

theorem cross₄₂ (v : Chart T) (h : v.meets 2) (G : PairBox I R) :
    cap₂ (first₄ G) = cap₂ (L.second₄ v G) ∧
    cap₂ (first₄ G) = G := by
  have hd : v.d = -v.b := by
    have s := (v.h₄ h.1).2.1
    have t := (v.h₂ h.2).2.2.2
    rw [s] at t
    rw [←t,neg_neg]
  rw [first₄,second₄,capLeft,capLeft,one_mul,hd,Matrix.mul_assoc,L.coherence,mul_one]
  exact ⟨rfl,rfl⟩

theorem cross₄₃ (v : Chart T) (h : v.meets 3) (G : PairBox I R) :
    cap₃ (first₄ G) = L.third v (L.second₄ v G) ∧
    cap₃ (first₄ G) = G := by
  have hd := (v.h₃ h.2).2.2.1
  have hba : v.b = v.a := (v.h₃ h.2).1.symm.trans (v.h₄ h.1).1
  rw [first₄,second₄,third,capRight,capRight,mul_one,hd,hba,
    ←Matrix.mul_assoc (L.θ v.w),L.coherence,one_mul,Matrix.mul_assoc,
    L.coherence,mul_one]
  exact ⟨rfl,rfl⟩

theorem atSource (v : Chart T) (h : v.meets 4) :
   L.first₁ v 1 = first₄ (L.θ v.w) ∧
   L.second₁ v 1 = L.second₄ v (L.θ v.w) := by
  have d := (v.h₁ h.1).2.2.1.trans (v.h₄ h.2).1
  have b : v.b = -v.w := by rw [(v.h₁ h.1).1,neg_neg]
  exact ⟨rfl,by rw [second₁,second₄,one_mul,b,L.coherence,d]⟩

theorem atTarget (v : Chart T) (h : v.meets 5) (P : FourBox I R) :
    last (cap₂ P) = last (L.third v P) := by
  have a := (v.h₂ h.1).1
  rw [finalPair]
  change (cap₃ P).trace = (L.θ v.w * cap₃ P * L.θ (-v.a)).trace
  rw [Matrix.trace_mul_cycle,a,L.inverse,one_mul]

end Reflection
end KSLocal
