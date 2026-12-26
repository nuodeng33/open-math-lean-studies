module

public import TensorFrontiers.TR19.Hopf.Product
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Ring.Parity

/-! Finite characteristic-two coefficients of products of three-variable linear forms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

open Borsuk

def pick (b : Bool) (i : ℕ) (v : Bool) : Bool :=
  if i = 0 then false else if b then v else false

/-- Coefficient modulo two of X^i Y^j Z^k in the product of the indicated forms. -/
def coeff : List Character → ℕ → ℕ → ℕ → Bool
  | [], i, j, k => (i == 0 && j == 0 && k == 0)
  | c::cs, i, j, k =>
      (pick c.1 i (coeff cs (i-1) j k) ^^ pick c.2.1 j (coeff cs i (j-1) k)) ^^
        pick c.2.2 k (coeff cs i j (k-1))

theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  cases a <;> cases b <;> decide

theorem bit_pick (a b : Bool) (i : ℕ) :
    bit (pick a (i+1) b) = bit a * bit b := by
  cases a <;> simp [pick,bit]

def pairChar : Character := (true,true,false)

theorem coeff_pair (i j : ℕ) :
    bit (coeff (List.replicate (i+j) pairChar) i j 0) =
      ((i+j).choose j : Bit) := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => decide
    | succ j ih =>
      simp [List.replicate_succ,coeff,pick,pairChar] at ih ⊢
      exact ih
  | succ i ih =>
    have z : bit (coeff (List.replicate i pairChar) i 0 0) = 1 := by simpa using ih 0
    induction j with
    | zero => simpa [List.replicate_succ,coeff,pick,pairChar] using z
    | succ j ihj =>
      have hleft := ih (j+1)
      rw [show i+(j+1) = i+1+j by omega] at hleft
      rw [show i.succ + j.succ = (i.succ+j).succ by rfl,
        Nat.choose_succ_succ,Nat.cast_add,← ihj,← hleft,
        List.replicate_succ,coeff,bit_xor,bit_xor]
      simp [bit,pick,pairChar,add_comm]

theorem bit_odd {n : ℕ} (h : Odd n) : (n : Bit) = 1 := by
  obtain ⟨k,hk⟩ := h
  rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one,
    show (2 : Bit) = 0 by decide,zero_mul,zero_add]

end TensorFrontiers.TR19.Hopf
