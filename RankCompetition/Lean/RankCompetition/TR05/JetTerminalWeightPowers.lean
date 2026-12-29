module

public import RankCompetition.TR05.JetTerminalWeightZero

/-!
Two integral weight functions turn the observations into polynomials in a real
parameter. The term subtracted in each reversed column has strictly positive degree.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter
open scoped Topology Classical

namespace RankCompetition.TR05.Jet.Terminal.Weight

variable {k : ℕ}

def exponent (n j : ℕ) : ℕ := (n-1-j) + (j-n)

def frontPower (n j : ℕ) : ℕ := j+j+1-(n+n)

def backPower (n j : ℕ) : ℕ := n+n-(j+j+1)

def weighted (n : ℕ) (g : ℕ → Fin k → ℝ) (t : ℝ) (j : ℕ) (a : Fin k) : ℝ :=
  t ^ exponent n j * g j a

def forward (n : ℕ) (g : ℕ → Fin k → ℝ) (t : ℝ) (m : ℕ) (a : Fin k) : ℝ :=
  t ^ frontPower n m * g m a

def backward (N n p : ℕ) (g : ℕ → Fin k → ℝ) (t : ℝ) (m : ℕ) (a : Fin k) : ℝ :=
  let d := N-1-p
  let j := N-1-(m-d)
  (if m ≤ p then t ^ backPower n (p-m) * g (p-m) a else 0) -
    (if d ≤ m then t ^ (backPower n j + 2*d) * g j a else 0)

variable {N n p s b : ℕ} (g : ℕ → Fin k → ℝ)

theorem forward_zero (n m : ℕ) :
    forward n g 0 m = if m < n then g m else 0 := by
  funext i
  unfold forward
  by_cases h : m < n
  · rw [show frontPower n m = 0 by unfold frontPower; omega,
      pow_zero, one_mul, ite_eq_left h]
  · rw [zero_pow (show frontPower n m ≠ 0 by unfold frontPower; omega),
      zero_mul, ite_eq_right h]
    rfl

theorem backward_zero (hp : p+1 < N) (n m : ℕ) :
    backward N n p g 0 m = reversePart n p g m := by
  funext i
  simp only [backward, reversePart]
  have h (j : ℕ) : (0 : ℝ) ^ (backPower n j + 2*(N-1-p)) = 0 := zero_pow (by omega)
  simp only [h, zero_mul, ite_self, sub_zero]
  by_cases hm : m+n ≤ p
  · rw [ite_eq_left (show m ≤ p by omega),
      show backPower n (p-m) = 0 by unfold backPower; omega,
      pow_zero, one_mul, ite_eq_left hm]
  · rw [ite_eq_right hm]
    split
    · rw [zero_pow (show backPower n (p-m) ≠ 0 by unfold backPower; omega), zero_mul]
      rfl
    · rfl

theorem forward_scale (hn : 1 ≤ n) (hs : s ≤ b) (t : ℝ) (i : Fin k) :
    t^(n-1+s) * forward n g t (b-s) i = t^b * weighted n g t (b-s) i := by
  have h : n-1+s + frontPower n (b-s) = b + exponent n (b-s) := by
    unfold frontPower exponent
    omega
  rw [forward, weighted, ← mul_assoc, ← pow_add, h, pow_add, mul_assoc]

theorem backward_scale (hp : p+1 < N) (hn : n ≤ p) (hs : s ≤ b) (hb : b < N)
    (t : ℝ) (i : Fin k) :
    t^(p-n+s) * backward N n p g t (b-s) i =
      t^b * ((if N-1-p+(b-s) < N then weighted n g t (N-1-(N-1-p+(b-s))) i else 0) -
        (if N-1-p ≤ b-s then weighted n g t (N-1-(b-s-(N-1-p))) i else 0)) := by
  simp only [backward, mul_sub]
  congr 1
  · by_cases h : b-s ≤ p
    · have he : p-n+s + backPower n (p-(b-s)) = b + exponent n (p-(b-s)) := by
        unfold backPower exponent
        omega
      rw [ite_eq_left h, ite_eq_left (by omega),
        show N-1-(N-1-p+(b-s)) = p-(b-s) by omega, weighted,
        ← mul_assoc, ← pow_add, he, pow_add, mul_assoc]
    · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero, mul_zero]
  · by_cases h : N-1-p ≤ b-s
    · have he : p-n+s + (backPower n (N-1-(b-s-(N-1-p))) + 2*(N-1-p)) =
          b + exponent n (N-1-(b-s-(N-1-p))) := by
        unfold backPower exponent
        omega
      rw [ite_eq_left h, ite_eq_left h, weighted, ← mul_assoc, ← pow_add, he,
        pow_add, mul_assoc]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]

end RankCompetition.TR05.Jet.Terminal.Weight
