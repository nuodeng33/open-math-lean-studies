module

public import RankCompetition.TR05.JetCircuitRoutes
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Sqrt

/-!
Offset the squares by a common base. All secondary widths now lie in an interval of length L.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Duo

variable {a b c h r q s : ℕ}
variable {L : ℕ}

structure Narrow (a b c r q L : ℕ) : Prop where
  min : 4 ≤ q
  order : a ≤ b
  width : 2*q+3+L ≤ a
  step : 2*L+2 ≤ q
  margin : a+b-2 < (L+1)*(q-2-L)
  blocks : 3 ≤ c
  dimension : r*(a+b+c-2) ≤ a*b*c
  base : q*c ≤ r
  top : r < (q+1)*c

def shiftBase (q L : ℕ) := (q-2)/2-L

theorem shifted (hq : 4 ≤ q) (hL : 2*L+2 ≤ q)
    (h : s < (L+1)*(q-2-L)) :
    let m := (q-2)/2
    let d := shiftBase q L
    let z := Nat.sqrt (d^2+s)
    d ≤ z ∧ z ≤ m ∧ z^2 ≤ d^2+s ∧ d^2+s ≤ z^2+(q-2) ∧ z+1 ≤ q-1 := by
  intro m d z
  have hd : d+L=m := by unfold d m shiftBase;omega
  have hd' : d+m+1 ≥ q-2-L := by unfold m at *;omega
  have he : d^2+s < (m+1)^2 := by
    have hu : (L+1)*(d+m+1)+d^2=(m+1)^2 := by rw [← hd];ring
    have hv := Nat.mul_le_mul_left (L+1) hd'
    omega
  have h₀ : z^2 ≤ d^2+s := by rw [sq]; exact Nat.sqrt_le _
  have h₁ : d^2+s < (z+1)^2 := by rw [sq (z+1)]; exact Nat.lt_succ_sqrt _
  have hl : z ≤ m := by
    by_contra! h'
    have := Nat.pow_le_pow_left (by omega : m+1 ≤ z) 2
    omega
  have h₂ : d ≤ z := by
    by_contra! h'
    have := Nat.pow_le_pow_left (by omega : z+1 ≤ d) 2
    omega
  have ht : (z+1)^2=z^2+2*z+1 := by ring
  unfold m at *
  exact ⟨h₂,hl,h₀,by omega,by omega⟩

end RankCompetition.TR05.Jet.Duo
