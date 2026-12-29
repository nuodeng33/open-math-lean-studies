import LadderExample
import Mathlib.RingTheory.Coprime.Lemmas

noncomputable section
namespace SlopeOrders
variable {r m c μ N k f e : ℚ}

def moment (r v t : ℚ) (i : ℕ) := t^i * (r + (i:ℚ)*v)

variable {v t : ℚ}

theorem leftId (r v t : ℚ) (n : ℕ) :
    ((n:ℚ)+1)*t*moment r v t n - (n:ℚ)*moment r v t (n+1) = t^(n+1)*r := by
  unfold moment
  rw [pow_succ]
  push_cast
  ring

theorem rightId (r v t : ℚ) (n : ℕ) :
    moment r v t (n+1) = t^n * (((n:ℚ)+1)*moment r v t 1 - (n:ℚ)*t*r) := by
  unfold moment
  rw [pow_succ]
  push_cast
  ring

theorem minor (r v t : ℚ) (n : ℕ) :
    (moment r v t (n+1))^2 - moment r v t n * moment r v t (n+2) =
       (t^(n+1)*v)^2 := by
  unfold moment
  rw [pow_succ t (n+1),pow_succ t n]
  push_cast
  ring

theorem leftInt {a b R : ℤ} {n : ℕ} (h : IsCoprime a b) (hb : b ≠ 0)
    (X Y : ℤ) (hX : (X:ℚ) = moment R v ((a:ℚ)/b) n)
    (hY : (Y:ℚ) = moment R v ((a:ℚ)/b) (n+1)) :
    b^n ∣ R := by
  have hp : IsCoprime (b^n) (a^(n+1)) := h.symm.pow
  apply hp.dvd_of_dvd_mul_left
  refine ⟨((n:ℤ)+1)*a*X-(n:ℤ)*b*Y,?_⟩
  have hh : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have hid := leftId R v ((a:ℚ)/b) n
  rw [← hX,← hY,div_pow] at hid
  field_simp at hid
  apply (Int.cast_injective (α:=ℚ))
  push_cast
  apply mul_left_cancel₀ hh
  linear_combination -hid

theorem rightInt {a b R : ℤ} {n : ℕ} (h : IsCoprime a b) (hb : b ≠ 0)
    (X Y : ℤ) (hX : (X:ℚ) = moment R v ((a:ℚ)/b) 1)
    (hY : (Y:ℚ) = moment R v ((a:ℚ)/b) (n+1)) :
    a^n ∣ Y := by
  have hp : IsCoprime (a^n) (b^(n+1)) := h.pow
  apply hp.dvd_of_dvd_mul_left
  refine ⟨((n:ℤ)+1)*b*X-(n:ℤ)*a*R,?_⟩
  have hh : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have hid := rightId R v ((a:ℚ)/b) n
  rw [← hX,← hY,div_pow] at hid
  field_simp at hid
  apply (Int.cast_injective (α:=ℚ))
  push_cast
  linear_combination hid

theorem bothEnds {a b R : ℤ} (h : IsCoprime a b) (hb : b ≠ 0)
    (M : ℕ → ℤ)
    (hM : ∀ j : ℕ, j ≤ 256 → (M j:ℚ) = moment R v ((a:ℚ)/b) j) :
    b^255 ∣ R ∧ a^255 ∣ M 256 := by
  have ha := hM 256 (by decide)
  exact ⟨leftInt h hb _ _ (hM 255 (by decide)) ha,
    rightInt h hb _ _ (hM 1 (by decide)) ha⟩

end SlopeOrders
