import SixthBranchInputs
import SixthBranchSquare
import SixthBranchLabels
import SixthBranchCoreScale
import SixthBranchCoordinates

/-! Specialize the 43 formal letters, retaining all thirty free labels.
The two fixed shifts are applied only in the deeper chart. -/
namespace MF25.ReflectionSixthPacket.Source.Calc
open RatJet MultiplicationBudget Lift Lift.Poly Lift.Poly.Weighted
set_option maxHeartbeats 2000000
set_option maxRecDepth 28000
variable {A : Type} [CommRing A]

def pad (μ : NormalB.Labels A) (i : ℕ) : A :=
  match i with
  | 10 => μ 30
  | 11 => μ 27
  | 12 => μ 28
  | 14 => μ 25
  | 15 => μ 26
  | 16 => μ 24
  | 17 => μ 23
  | 18 => μ 22
  | 19 => μ 21
  | _ => μ (Fin.ofNat 31 (i-21))

def word (μ : NormalB.Labels A) (z ω : A) (u : Column A) : ℕ → A
  | 0 => z
  | j+1 => if j=4 then ω else pack (pad μ) u j

theorem at_labels (μ : NormalB.Labels A) (hm : μ 29=1) (z ω : A) (u : Column A) :
    m (word μ z ω u)=μ := by
  funext j
  fin_cases j <;> first | rfl | exact hm.symm

theorem early {K : Type} [Field K] (γ : K →+* A) (μ : NormalB.Labels K)
    (z ω : A) (u : Column A) (hw : ω^2=u 4) :
    ∀ j<17, pack (γ ∘ Labels.six μ) u j=square (word (γ ∘ μ) z ω u) 5 (j+1) := by
  intro j hj
  interval_cases j <;> first | rfl | exact hw.symm

noncomputable section
variable [Algebra ℚ A]

def chart (b : Bool) (μ : NormalB.Labels A) (z : A) (u : Column A) :=
  if b then shift (algebraMap ℚ A (3/8)*μ 30) (algebraMap ℚ A (1/16)*μ 30)
    (raised secondWeight z u) z
  else raised firstWeight z u

theorem at_coord (b : Bool) (μ : NormalB.Labels A) (z ω : A) (u : Column A) (hw : ω^2=u 4) :
    coord b (word μ z ω u)=chart b μ z u := by
  funext j
  cases b <;> fin_cases j
  · change (letter 0 1).read (word μ z ω u)=z^1*u 0
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (letter 1 1).read (word μ z ω u)=z^1*u 1
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (letter 2 2).read (word μ z ω u)=z^2*u 2
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (letter 3 2).read (word μ z ω u)=z^2*u 3
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (root*root).read (word μ z ω u)=z^4*u 4
    rw [Expr.read_mul,root_read]
    change z^2*ω*(z^2*ω)=z^4*u 4
    rw [←hw]
    ring
  · change (letter 5 1).read (word μ z ω u)=z^1*u 5
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (letter 6 1).read (word μ z ω u)=z^1*u 6
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (letter 7 1).read (word μ z ω u)=z^1*u 7
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (letter 8 3).read (word μ z ω u)=z^3*u 8
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (letter 9 2).read (word μ z ω u)=z^2*u 9
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (letter 13 1).read (word μ z ω u)=z^1*u 10
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (num (3/8)*letter 10 1+letter 0 4).read (word μ z ω u)=
        algebraMap ℚ A (3/8)*μ 30*z+z^4*u 0
    rw [Expr.read_add,Expr.read_mul,num_read,letter_read _ (by decide) (by decide),
      letter_read _ (by decide) (by decide)]
    change algebraMap ℚ A (3/8)*(z^1*μ 30)+z^4*u 0=_
    ring
  · change (letter 1 4).read (word μ z ω u)=z^4*u 1
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (letter 2 2).read (word μ z ω u)=z^2*u 2
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (letter 3 2).read (word μ z ω u)=z^2*u 3
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (root*root).read (word μ z ω u)=z^4*u 4
    rw [Expr.read_mul,root_read]
    change z^2*ω*(z^2*ω)=z^4*u 4
    rw [←hw]
    ring
  · change (letter 5 4).read (word μ z ω u)=z^4*u 5
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (num (1/16)*letter 10 1+letter 6 4).read (word μ z ω u)=
        algebraMap ℚ A (1/16)*μ 30*z+z^4*u 6
    rw [Expr.read_add,Expr.read_mul,num_read,letter_read _ (by decide) (by decide),
      letter_read _ (by decide) (by decide)]
    change algebraMap ℚ A (1/16)*(z^1*μ 30)+z^4*u 6=_
    ring
  · change (letter 7 4).read (word μ z ω u)=z^4*u 7
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (letter 8 3).read (word μ z ω u)=z^3*u 8
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (letter 9 2).read (word μ z ω u)=z^2*u 9
    rw [letter_read _ (by decide) (by decide)]
    rfl
  · change (letter 13 7).read (word μ z ω u)=z^7*u 10
    rw [letter_read _ (by decide) (by decide)]
    rfl

theorem at_actual (b : Bool) (μ : NormalB.Labels A) (hm : μ 29=1) (z ω : A)
    (u : Column A) (hw : ω^2=u 4) :
    actual b (word μ z ω u)=generic μ (chart b μ z u) z (z^2*ω) := by
  rw [actual,at_labels μ hm,at_coord b μ z ω u hw,root_read]
  rfl

#print axioms at_labels
#print axioms early
#print axioms at_coord
#print axioms at_actual
end
end MF25.ReflectionSixthPacket.Source.Calc
