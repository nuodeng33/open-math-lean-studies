import SharedRows

namespace KSShared

/-- The genus and two alternatives are external geometric inputs. -/
structure Curves (d g a : ℕ) : Prop where
  spin : 512*d ≤ g
  adjunction : g ≤ 1+a*a
  type : 3072*d ≤ 5*g+1 ∨ (1 < d → 9*(d*d+1)+2 ≤ 2*g)

namespace Curves
variable {d g a : ℕ} (G : Curves d g a)
include G

theorem high (hd : 257 ≤ d) : 398 ≤ a := by
  have ha := G.adjunction
  by_contra hh
  have he : a*a ≤ 397*397 := Nat.mul_le_mul (by omega) (by omega)
  have hdd : 257*257 ≤ d*d := Nat.mul_le_mul hd hd
  rcases G.type with hx | hi
  · omega
  · have := hi (by omega)
    omega

theorem aboveTwo {n : ℕ} (hn : 3 ≤ n) (hc : 512 ≤ n*d) : 796 ≤ n*a := by
  have hspin := G.spin
  have ha := G.adjunction
  by_cases h : 512 ≤ n
  · have hp : 0 < d := by
      by_contra hx
      have hz : d = 0 := by omega
      rw [hz,Nat.mul_zero] at hc
      omega
    have h₂ : 2 ≤ a := by
      by_contra hx
      have he : a*a ≤ 1*1 := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact Nat.le_trans (show 796 ≤ 512*2 by decide) (Nat.mul_le_mul h h₂)
  by_contra hx
  have hm : n*n ≤ n*511 := Nat.mul_le_mul_left _ (by omega)
  have hA : (n*a)*(n*a) ≤ 795*795 := Nat.mul_le_mul (by omega) (by omega)
  have hB : 512*n*512 ≤ (n*n)*(512*d) := by
    have hv := Nat.mul_le_mul_left (512*n) hc
    exact Nat.le_trans hv (le_of_eq (by ac_rfl))
  have hC : (n*n)*(512*d) ≤ n*n+(n*a)*(n*a) := by
    have hv := Nat.mul_le_mul_left (n*n) (Nat.le_trans hspin ha)
    rw [Nat.mul_add,Nat.mul_one] at hv
    exact Nat.le_trans hv (le_of_eq (by congr 1; ac_rfl))
  rw [Nat.mul_comm n 511] at hm
  rw [Nat.mul_comm (512*n) 512] at hB
  omega

end Curves

variable {K X : Type} [Field K] {n d g a : ℕ}
theorem oneSide (T : Rows K X 512 n d) (G : Curves d g a) : 796 ≤ n*a := by
  have hn := T.several (by decide)
  have hc := T.cost
  by_cases he : n=2
  · have hd : 2 ≤ d := by rw [he] at hc; omega
    have ht := T.strict hd
    rw [he] at ht ⊢
    have := G.high (by omega)
    omega
  · exact G.aboveTwo (by omega) hc

theorem shared {Y : Type} {n' g' a' : ℕ}
    (L : Rows K X 512 n d) (R : Rows K Y 512 n' d)
    (A : Curves d g a) (B : Curves d g' a') :
    796 ≤ n'*a ∧ 796 ≤ n*a' :=
  ⟨oneSide R A, oneSide L B⟩

end KSShared
