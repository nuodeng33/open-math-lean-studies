import CurveScanOrbit
import Mathlib.Algebra.Group.Pi.Basic

/-! For a lattice automorphism congruent to the identity modulo three,
every bounded forward trajectory is stationary. This argument uses no
choice of a period and no estimate on the dimension of the lattice. -/
namespace CurveScan
variable {I : Type*}

def boundedBy (u : ℕ → I → ℤ) (B : ℕ) :=
  ∀ n i, -(B:ℤ) ≤ u n i ∧ u n i ≤ B

def congruent (g : (I → ℤ) →+ (I → ℤ)) :=
  ∀ v, ∃ w : I → ℤ, g v - v = (3:ℕ) • w

theorem constant_increment {u : ℕ → I → ℤ} (c : I → ℤ)
    (hc : ∀ n, u (n+1) - u n = c) (n : ℕ) (i : I) :
    u n i = u 0 i + n * c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hv := congrFun (hc n) i
    simp only [Pi.sub_apply] at hv
    rw [Nat.cast_succ, add_mul, one_mul]
    omega

theorem bounded_increment {u : ℕ → I → ℤ} {B : ℕ} (h : boundedBy u B)
    (c : I → ℤ) (hc : ∀ n, u (n+1) - u n = c) :
    ∀ n, u n = u 0 := by
  have he (i : I) : c i = 0 := by
    have h0 := h 0 i
    have hk := h (2*B+1) i
    have hu := constant_increment c hc (2*B+1) i
    push_cast at hu
    rcases lt_trichotomy (c i) 0 with hl|hz|hr
    · have hs := mul_le_mul_of_nonneg_left (show c i ≤ -1 by omega)
        (show (0:ℤ) ≤ 2*B+1 by omega)
      omega
    · exact hz
    · have hs := mul_le_mul_of_nonneg_left (show 1 ≤ c i by omega)
        (show (0:ℤ) ≤ 2*B+1 by omega)
      omega
  intro n
  funext i
  rw [constant_increment c hc n, he, mul_zero, add_zero]

theorem stationary (g : (I → ℤ) →+ (I → ℤ)) (hm : congruent g)
    (u : ℕ → I → ℤ) (step : ∀ n, u (n+1) = g (u n))
    (B : ℕ) (h : boundedBy u B) :
    ∀ n, u n = u 0 := by
  induction B generalizing u with
  | zero =>
    intro n
    funext i
    have h0 := h 0 i
    have hn := h n i
    omega
  | succ B ih =>
    choose w hw using fun n => hm (u n)
    have hu (n : ℕ) : u (n+1) - u n = (3:ℕ) • w n := by rw [step, hw]
    have hs (n : ℕ) : w (n+1) = g (w n) := by
      have he : (3:ℕ) • w (n+1) = (3:ℕ) • g (w n) := by
        rw [← map_nsmul, ← hu, ← hu, map_sub, ← step, ← step]
      funext i
      have ht := congrFun he i
      simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at ht
      omega
    have hb : boundedBy w B := by
      intro n i
      have ht := congrFun (hu n) i
      simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at ht
      have h0 := h n i
      have h1 := h (n+1) i
      omega
    have hfix := ih w hs hb
    exact bounded_increment h ((3:ℕ) • w 0) fun n => by rw [hu, hfix]

end CurveScan
