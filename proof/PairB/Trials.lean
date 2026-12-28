module

public import ABCCommon.Data

/-! The independent coordinates and finite real test of PAIR-CHARTS §2, equations (6) and (7). -/
@[expose] public section
namespace MultiplicationBudget.PairB
open Polynomial ABCCommon Filter Topology Set
noncomputable section

abbrev Four := Fin 4 → ℝ
abbrev Six := Fin 6 → ℝ
abbrev Triple := Fin 3 → ℝ
abbrev Data := Base × Four × Six

def x (z : Data) : Triple :=
  ![z.2.1 0+z.1 5,z.2.1 1+z.1 6,z.2.1 2+z.1 7]

def n (z : Data) (b : ℝ) : Six := z.2.2 - b • Z z.1
def c (z : Data) (b : ℝ) := z.2.1 0+b*z.1 2
def f (z : Data) (b : ℝ) := z.2.1 1+b*z.1 3

def first (z : Data) (b : ℝ) : ℝ := n z b 0
def second (z : Data) (b : ℝ) := n z b 1 - first z b*c z b
def third (z : Data) (b : ℝ) := n z b 2 - first z b*f z b

def y (z : Data) (b : ℝ) : Triple :=
  ![n z b 3-b*second z b-first z b*b*z.1 5,
    n z b 4-b*third z b-first z b*b*z.1 6,
    n z b 5-c z b*third z b-f z b*second z b-first z b*b*z.1 7]

def atPole (p : Base) : Triple := ![p 2,p 3,2*p 2*p 3]

def parallel (v w : Triple) := ∀ i j, v i * w j = v j * w i

def linear (z : Data) (b : ℝ) := z.2.1 2 = -z.1 4*b ∧ z.2.1 3 = -z.1 7*b

def finiteTrial (z : Data) (b : ℝ) := linear z b ∧ parallel (x z) (y z b)

def infiniteTrial (z : Data) := z.1 4 = 0 ∧ z.1 7 = 0 ∧ parallel (x z) (atPole z.1)

def exactTrial (z : Data) (b B : ℝ) := linear z b ∧ y z b = B • x z

def realized : Set Data := {z | z.1 4 ≠ 0 ∧ ∃ b B, exactTrial z b B}

def criterion (z : Data) := (∃ b, finiteTrial z b) ∨ infiniteTrial z

variable {v w : Triple}

lemma parallel.swap (h : parallel v w) : parallel w v := by
  intro i j
  rw [mul_comm _ (v j),mul_comm _ (v i)]
  exact h j i

lemma parallel.scale (v : Triple) (t : ℝ) : parallel v (t • v) := by
  intro i j
  simp only [Pi.smul_apply,smul_eq_mul];ring

lemma parallel.factor (h : parallel v w) (hv : v ≠ 0) : ∃ t : ℝ, w = t • v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  rw [Pi.zero_apply] at hi
  refine ⟨w i / v i,?_⟩
  ext j
  rw [Pi.smul_apply,smul_eq_mul]
  apply (mul_right_cancel₀ hi)
  rw [mul_right_comm _ _ (v i),div_mul_cancel₀ _ hi,mul_comm _ (v i),mul_comm (w i)]
  exact h i j

end
end MultiplicationBudget.PairB
