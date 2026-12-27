import FirstPeakSeven
import SecondOriginalHConstant

/-! The unramified high coefficients in the two small-coordinate
charts. The formulas are valid without normalizing either pivot. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Small
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 28000

variable {K : Type} [Field K] [CharZero K]

def word (w : RowInput K) : ℕ → K
  | 1 => w.d
  | 2 => w.f
  | 3 => w.t
  | 4 => w.c
  | 5 => w.s
  | 6 => w.r
  | 7 => w.g
  | _ => 0

omit [CharZero K] in
theorem recorded (w : RowInput K) (ha : w.a=0) (hb : w.b=0) (hx : w.x=0) (hu : w.u=0) :
    data (word w)=w := by
  change (⟨0,0,w.d,w.f,w.g,0,w.t,0,w.c,w.s,w.r⟩ : RowInput K)=w
  nth_rw 1 [←ha]
  nth_rw 1 [←hb]
  nth_rw 1 [←hx]
  nth_rw 1 [←hu]

theorem leaders (w : RowInput K) (ha : w.a=0) (hb : w.b=0) (hx : w.x=0) (hu : w.u=0) :
    let Y := (X:K[X])^32
    let T := sectionT Y w
    hOf Y T=0 ∧ (lOf Y T).coeff 3=0 ∧ (wOf Y T).coeff 1=0 ∧ (wOf Y T).coeff 2=0 ∧
      (pOf Y T).coeff 7=algebraMap ℚ K (2/3)*w.f*w.g ∧
      (pOf Y T).coeff 6=2*w.d^2*w.f+algebraMap ℚ K (1/3)*w.g^2 := by
  have y : Centered ((X:K[X])^32) 32 := by
    rw [←target (word w)]
    exact MF25.ReflectionSixthPacket.Source.Calc.centered _ (by decide) topY
  have h := (actual_second_H_constant y w).2.2.2.2
  rw [ha,hb] at h
  norm_num [coeff_X_pow] at h
  have k := read_leaders (word w) (by change (0:K)^(0+1)=0;simp)
  rw [recorded w ha hb hx hu] at k
  refine ⟨?_,k⟩
  exact h

#print axioms recorded
#print axioms leaders
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Small
