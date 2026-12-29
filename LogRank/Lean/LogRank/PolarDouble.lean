module

public import LogRank.PolarRise

/-! Two bits reduce the common missed fraction from one over four m to one over four m squared. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v : ℝ}

theorem Frequent.double (h : Frequent f (1-a) (1-a) c) (h₀ : 0 ≤ a) (h₁ : a ≤ 1) :
    Frequent f (1-4*a*a) (1-4*a*a) (c+2) := by
  have hg : Frequent f (1-grow a) (1-a*a) (c+1) := by
    rw [grow,sub_sub_cancel]
    exact h.square (by linarith) h₀
  have hf := hg.transpose.square (show 0 ≤ 1-a*a by nlinarith) (grow_pos h₀ h₁)
  have hs : grow a * grow a ≤ 4*a*a := by
    have hn := grow_pos h₀ h₁
    have hx : grow a ≤ 2*a := by unfold grow; nlinarith
    nlinarith only [mul_self_le_mul_self hn hx]
  exact hf.transpose.weaken (by linarith) (by nlinarith [sq_nonneg (a*a)]) le_rfl

def miss (m : ℕ) := (1 : ℝ)/(4*m)

theorem Frequent.amplify (h : Frequent f (1-miss m) (1-miss m) c) (hm : 0 < m)
    (d : ℕ) : Frequent f (1-miss (m^(2^d))) (1-miss (m^(2^d))) (c+2*d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have hv : 0 < (m : ℝ)^(2^d) := by positivity
    have hx : 1 ≤ (m : ℝ)^(2^d) := one_le_pow₀ (by exact_mod_cast hm)
    have he : miss (m^(2^(d+1))) = 4*miss (m^(2^d))*miss (m^(2^d)) := by
      simp only [miss,Nat.cast_pow,pow_succ 2 d,pow_mul]
      field_simp
    rw [he,show c+2*(d+1) = c+2*d+2 by omega]
    apply ih.double
    · unfold miss
      positivity
    simp only [miss,Nat.cast_pow]
    exact div_le_one_of_le₀ (by linarith) (by positivity)

end LogRank.Polar
