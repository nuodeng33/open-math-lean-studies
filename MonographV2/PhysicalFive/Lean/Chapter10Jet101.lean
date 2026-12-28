import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! Arithmetic of first-order terms at the fixed residue field. -/
namespace StructureCompetition.Physical45.CompensationRoots.Check101
set_option autoImplicit false
set_option maxRecDepth 6000

abbrev K := ZMod 101
instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-- A value and its coefficient of ε, with ε² = 0. -/
structure J where
  val : K
  d : K
  deriving DecidableEq

instance (n : ℕ) : OfNat J n := ⟨⟨n,0⟩⟩
instance : Add J := ⟨fun a b => ⟨a.val+b.val,a.d+b.d⟩⟩
instance : Sub J := ⟨fun a b => ⟨a.val-b.val,a.d-b.d⟩⟩
instance : Neg J := ⟨fun a => ⟨-a.val,-a.d⟩⟩
instance : Mul J := ⟨fun a b => ⟨a.val*b.val,a.d*b.val+a.val*b.d⟩⟩
instance : Div J := ⟨fun a b =>
  ⟨a.val/b.val,(a.d*b.val-a.val*b.d)/(b.val*b.val)⟩⟩

def sq (x : J) : J := x*x

def pos (u : K) : K := 14+65*u+29*u^2+76*u^3

theorem positions :
    pos 15 = 0 ∧ pos 75 = 0 ∧ pos 97 = 0 ∧
    (15:K)⁻¹ = 27 ∧ (75:K)⁻¹ = 66 ∧ (97:K)⁻¹ = 25 ∧
    (76:K) ≠ 0 := by decide +kernel

theorem constants :
    (2:K) ≠ 0 ∧ (3:K) ≠ 0 ∧ (4:K) ≠ 0 ∧ (9:K) ≠ 0 ∧
    (516:K) ≠ 0 ∧ (258:K) ≠ 0 ∧ (183184128:K) ≠ 0 ∧
    (91592064:K) ≠ 0 ∧ (20353792:K) ≠ 0 ∧
    (-1/3 - 2*(-783751277/183184128):K) ≠ 0 := by decide +kernel

#print axioms positions
end StructureCompetition.Physical45.CompensationRoots.Check101
