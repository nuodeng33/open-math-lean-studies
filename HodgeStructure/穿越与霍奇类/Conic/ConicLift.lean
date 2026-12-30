import ConicMod
import Mathlib.Tactic.Ring

namespace Conic
open MvPolynomial
variable {I : Type*} {p : ℕ} [Fact p.Prime]

theorem cancel_p {N r : ℤ} {F Q L G : MvPolynomial I ℤ}
    (e : (((p:ℤ)*N : ℤ) : MvPolynomial I ℤ)*F =
       (((p:ℤ)*r : ℤ) : MvPolynomial I ℤ)*L + Q*((p : MvPolynomial I ℤ)*G)) :
    (N : MvPolynomial I ℤ)*F = r*L + Q*G := by
  have h : (p : MvPolynomial I ℤ) ≠ 0 := by
    rw [←map_natCast (C : ℤ →+* MvPolynomial I ℤ), Ne,←map_zero (C : ℤ →+* MvPolynomial I ℤ)]
    exact fun he => (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p:ℤ) ≠ 0)
      (C_injective _ _ he)
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast] at e
  apply mul_left_cancel₀ h
  rw [mul_add,←mul_assoc,←mul_assoc (p : MvPolynomial I ℤ) (r : MvPolynomial I ℤ),
    mul_left_comm (p : MvPolynomial I ℤ) Q]
  exact e

theorem full_order {N r : ℤ} (F Q L G : MvPolynomial I ℤ)
    (hq : reduce p Q ≠ 0) (hl : ¬ reduce p Q ∣ reduce p L)
    (e : (N : MvPolynomial I ℤ)*F = r*L + Q*G)
    (k : ℕ) (hn : (p:ℤ)^k ∣ N) : (p:ℤ)^k ∣ r := by
  induction k generalizing N r G with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at hn ⊢
    obtain ⟨m,hm⟩ := hn
    rw [mul_assoc] at hm
    obtain ⟨⟨r',hr⟩,⟨G',hg⟩⟩ := mod_step F Q L G ⟨_,hm⟩ hq hl e
    rw [hm,hr,hg] at e
    rw [hr]
    exact mul_dvd_mul_left _ (ih G' (cancel_p e) ⟨m,rfl⟩)

end Conic
