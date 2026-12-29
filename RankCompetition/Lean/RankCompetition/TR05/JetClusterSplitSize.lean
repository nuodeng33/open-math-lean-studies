module

public import RankCompetition.TR05.JetClusterTwo

/-!
Width bounds for the two-square construction in the long last dimension.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Cluster
open Circuit Polynomial RankCompetition.TR05.Group
variable {I T A B : Type} {a b c p N d r : ℕ}
namespace Split
variable {q L M : ℕ}

/-- Once the carry fits, no further row-width test is needed beyond the
triangle layer. -/
theorem room (ha : 6 ≤ a) (hab : a ≤ b) (hc : a+b ≤ c+1)
    (hd : q*(a+b+c-2) ≤ a*b) (hw : a+b-3 < (L+1)^2) (hl : L+2≤q) :
    2*q+2 ≤ a ∧ 3*q+2 ≤ b := by
  have hq : 4 ≤ q := by
    by_contra! hh
    have := Nat.pow_le_pow_left (by omega : L+1 ≤ 2) 2
    omega
  have h₁ : q*((2*a-3)+2*b) ≤ a*b :=
    (Nat.mul_le_mul_left _ (by omega)).trans hd
  have h₂ : 2*q ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<b)
    nlinarith only [h₁]
  have h₃ : 2*q+2 ≤ a := by
    by_contra! h
    have hy := Nat.mul_le_mul_right b (show a ≤ 2*q+1 by omega)
    have hx := Nat.mul_le_mul_left q (show q ≤ 2*a-3 by omega)
    have := Nat.pow_le_pow_left (show L+1≤q by omega) 2
    nlinarith only [this,hx,hy,h₁,hw,show b≤a+b-3 by omega]
  have h₄ : q*(4*b-3) ≤ b*b := by
    have he : 4*b-3 = ((2*a-3)+2*b)+2*(b-a) := by omega
    rw [he,mul_add]
    have := Nat.mul_le_mul_right (b-a) (h₂.trans hab)
    nlinarith only [h₁,this,congrArg (fun v => b*v) (Nat.add_sub_of_le hab)]
  refine ⟨h₃,?_⟩
  by_contra! h
  have h₅ := Nat.mul_le_mul_right b (show b+q-1 ≤ 4*q by omega)
  have h₆ := Nat.mul_le_mul_right b (show 2 ≤ q-1 by omega)
  nlinarith only [h₅,h₆,h₄,show 3*q < 2*b by omega,
    congrArg (fun v => q*v) (show 4*b-3+3=4*b by omega),
    congrArg (fun v => v*b) (show b+q-1=b+(q-1) by omega)]

end Split

end Cluster

end RankCompetition.TR05.Jet
