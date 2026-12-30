import KSFinalDyFour
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Fermat


/-- Positive and negative unit representatives at level e are indexed
    by powers of 5. The order-two letter has no sign choice. -/
inductive Letter where
  | half
  | node (sign : Bool) (e j : ℕ)
  deriving DecidableEq

open Letter

def live (a : ℕ) : Letter → Prop
  | half => True
  | node _ e j => e≤a ∧ j<2^e

def opposite : Letter → Letter
  | half => half
  | node b e j => node (!b) e j

theorem involutive (x : Letter) : opposite (opposite x)=x := by
  cases x <;> simp [opposite]

def norm (a e : ℕ) : ℤ[X] :=
  ∑ r∈Finset.range (2^(a-e)), (X^(2^e))^r

theorem normal_weight {a : ℕ} (j : Fin (a+1)) :
    norm a j.val=weight a (some j) := rfl

theorem norm_top (a : ℕ) : norm a a=1 := by simp [norm]

theorem norm_pull {a e : ℕ} (h : e≤a) : norm a e*modulus e=modulus a :=
  weight_mod (a:=a) ⟨e,by omega⟩

theorem norm_split {a e : ℕ} (h : e<a) :
    norm a e=norm a (e+1)*(1+X^(2^e)) := by
  have hn : modulus e≠0 := by
    intro hz
    have he := congrArg (Polynomial.eval (0:ℤ)) hz
    simp [modulus] at he
  have hh : (1+X^(2^e))*modulus e=modulus (e+1) := by
    rw [modulus,modulus,pow_succ, pow_mul]
    ring
  apply mul_right_cancel₀ hn
  rw [norm_pull h.le,mul_assoc,hh,norm_pull h]

def chargeP (a : ℕ) : Letter → ℤ[X]
  | half => 0
  | node b e j => if b then -(X^j*norm a e) else X^j*norm a e

def chargeB (a : ℕ) : Letter → ZMod 2
  | half => 1
  | node _ e _ => if e=a then 0 else 1

abbrev Ledger := ℤ[X] × ZMod 2

def mark (a : ℕ) (x : Letter) : Ledger := (chargeP a x,chargeB a x)

theorem two_zero : (1:ZMod 2)+1=0 := by decide +kernel

theorem opp_mark (a : ℕ) (x : Letter) : mark a (opposite x) = -mark a x := by
  cases x with
  | half => simp [mark,opposite,chargeP,chargeB]
  | node b e j => cases b <;> simp [mark,opposite,chargeP,chargeB]

end Fermat

end Dyadic
end
end KSFinal
