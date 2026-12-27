import FirstPeakInteger
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Bilinear certificates for the finite octic chart. A computation is
split by the five linear directions, never by a statement modulo a prime. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 2800000
set_option maxRecDepth 60000
variable {K : Type} [Field K]

def admissible : List (IP × IP) → Bool
  | [] => true
  | (p,q)::r => (safe p && safe q) && admissible r

def pairing (v : ℕ → K) : List (IP × IP) → K
  | [] => 0
  | (p,q)::r => Integer.read v p*Integer.read v q + pairing v r

theorem expand (v : ℕ → K) : ∀ w, admissible w=true →
    Integer.read v (blocks w).flatten=pairing v w
  | [],_ => rfl
  | (p,q)::r,h => by
    rw [admissible,Bool.and_eq_true,Bool.and_eq_true] at h
    rw [blocks,List.flatten_append,read_append,read_products v p q h.1.1 h.1.2,
      expand v r h.2,pairing]

theorem exact_value (v : ℕ → K) {w : List (IP × IP)} {c : ℤ}
    (h : admissible w=true) (e : collect 8 (blocks w)=[(0,c)]) :
    pairing v w=(c:K) := by
  rw [←expand v w h,←read_collect v 8,e,Integer.read,Integer.read,evalMKey_zero,
    mul_one,add_zero]

theorem exact_zero (v : ℕ → K) {w : List (IP × IP)}
    (h : admissible w=true) (e : collect 8 (blocks w)=[]) :
    pairing v w=0 := by
  rw [←expand v w h,←read_collect v 8,e,Integer.read]

def point (x t c r : K) : ℕ → K
  | 0 => x
  | 1 => t
  | 2 => c
  | 3 => r
  | _ => 1

theorem read_key (x t c r : K) (m : ℕ) :
    evalMKey (point x t c r) 43 0 m =
      x^(m%64)*(t^(m/64%64)*(c^(m/64/64%64)*(r^(m/64/64/64%64)*
        evalMKey (point x t c r) 39 4 (m/64/64/64/64)))) := by
  rfl

#print axioms expand
#print axioms exact_value
#print axioms exact_zero
#print axioms read_key
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank
