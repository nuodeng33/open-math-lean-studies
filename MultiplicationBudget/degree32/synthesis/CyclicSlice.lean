import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The cyclic pencil used in the six-node slice. The geometric
    statements about the generic fibre and real density are in cyclic-slice.md. -/
namespace MF25.CyclicSlice

theorem periodic {R : Type*} [CommRing R] (z t : R) (hz : z^6 = t*z)
    (k j : ℕ) : z^(5*j+(k+1)) = t^j * z^(k+1) := by
  induction j with
  | zero => simp
  | succ n ih =>
    have hbase : z^(k+1) * z^5 = t * z^(k+1) := by
      calc
        _ = z^k * z^6 := by ring
        _ = _ := by rw [hz]; ring
    rw [show 5*(n+1)+(k+1) = (5*n+(k+1))+5 by omega, pow_add, ih,
        mul_assoc, hbase, pow_succ]
    ring

/-- Only the cubic and quintic coordinates survive projection off the free registers. -/
theorem free_rows {K : Type*} [Field K] (a r₀ r₁ r₂ r₃ r₄ r₅ : K) :
    (∃ c₀ c₁ c₂ c₄ : K,
       r₀=c₀ ∧ r₁=c₁ ∧ r₂=c₂ ∧ r₃=4*a*c₄ ∧ r₄=c₄ ∧ r₅=0) ↔
       r₃-4*a*r₄=0 ∧ r₅=0 := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,h₃,h₄,h₅⟩
    exact ⟨by rw [h₃,h₄]; ring, h₅⟩
  · rintro ⟨h,k⟩
    exact ⟨_,_,_,_,rfl,rfl,rfl,sub_eq_zero.mp h,rfl,k⟩

theorem transverse_at_sample : (6:ℚ)*1-0*0=6 ∧ (6:ℚ) ≠ 0 := by norm_num

def headF {K : Type*} [Field K] (x : K) : K := (201376 + x * (64512240 + x * (565722720 + x * (225792840 + x * (3365856 + x * 496)))))

def headG {K : Type*} [Field K] (x : K) : K := (-138880 + x * (-101676900 + x * (-1538368800 + x * (-918058800 + x * (-14024400 + x * 16120)))))

/-- Primitive integer Bezout identity for the two weight-leading Taylor rows. -/
theorem heads_no_common_root {K : Type*} [Field K] [CharZero K] (x : K) :
    ¬ (headF x = 0 ∧ headG x = 0) := by
  rintro ⟨f, g⟩
  have h : (134718872979835319762058982750314925625 + x * (2219663725005832783758802707337192454640 + x * (1329123673618941659567388954336548647500 + x * (20305824344370415275656579266998202500 + x * (-23339872155164718384337063818558750))))) * headF x + (88756739471204671472000155820222887228 + x * (817202944640665544624798387238555176088 + x * (326893282630073935617144009297871691250 + x * (4873361134632943651533168656242695000 + x * 718149912466606719518063502109500)))) * headG x = (14802611787426412578373008070014863884435360 : K) := by
    unfold headF headG
    ring
  rw [f, g] at h
  norm_num at h

#print axioms periodic
#print axioms free_rows
#print axioms heads_no_common_root

end MF25.CyclicSlice
