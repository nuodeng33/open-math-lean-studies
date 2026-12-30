import SpokeComplete
import Mathlib.Data.Nat.Multiplicity

import Mathlib.Tactic.Linarith
namespace LocalArity
open Finset Polynomial
noncomputable section
variable {p q i j : ℕ}

theorem top_choose (hp : p.Prime) {n a : ℕ} (h : n+1 = p^a) :
    ∀ k ≤ n, ¬ p ∣ n.choose k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Nat.choose_zero_right]
    exact hp.not_dvd_one
  | succ k ih =>
    intro hk hh
    have hd := hp.dvd_choose_pow (n := a) (Nat.succ_ne_zero k)
      (show k+1 ≠ p^a by omega)
    rw [←h,Nat.choose_succ_succ] at hd
    exact ih (by omega) ((Nat.dvd_add_left hh).mp hd)

theorem growth (hp : p.Prime) (k : ℕ) : k+1 ≤ p^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have := Nat.mul_le_mul_left (p^k) hp.two_le
    omega

theorem parameters (hp : p.Prime) (ho : Odd p) (s : ℕ) :
    ∃ i : ℕ, 2*s < i ∧ 2*i+1 = p^(4*s+1) ∧ ¬p ∣ (i+i).choose i ∧
      let d := 2*i
      let b := d*(i+1)+2*i
      d*(2*i) < 2*b ∧ 2*b*s ≤ (s+2)*d*(2*i) := by
  obtain ⟨i,he⟩ := (ho.pow : Odd (p^(4*s+1)))
  have : 2*s < i := by have h := growth hp (4*s+1); omega
  refine ⟨i,this,by omega,top_choose hp (a := 4*s+1) (by omega) i (by omega),?_⟩
  dsimp only
  constructor
  · nlinarith
  · nlinarith

end
end LocalArity
