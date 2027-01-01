import QuadricReadDrop

namespace QuadricRead

/-- Index zero here means the twist t=1. -/
structure Flag (b : List ℤ) where
  surface : ℕ → ℕ
  three : ℕ → ℕ
  initial : surface 0 ≤ energy b
  step : ∀ i, surface (i+1) ≤ surface i + conic b i
  decrease : Drops surface (energy b+1)
  start : ∃ n, three 0 ≤ energy b ^ 2 + mass surface n
  next : ∀ i, three (i+1) ≤ three i + surface i
  decreaseThree : Drops three (3 * energy b + 2)

variable {b : List ℤ} (F : Flag b)

def M (L : ℕ) := 4*L^2+3*L
def J (L : ℕ) := 9*L^2+9*L+3

theorem surface_limit (i : ℕ) : F.surface i ≤ 2 * energy b := by
  have := accum F.step i
  have := conic_bound b i
  have := F.initial
  omega

theorem surface_clear {i : ℕ} (hi : 3*energy b+1 ≤ i) :
    F.surface i = 0 :=
  zero_from F.decrease (surface_limit F _) (by omega)

theorem surface_sum (i : ℕ) : mass F.surface i ≤ M (energy b) := by
  have h := all_cost F.decrease (surface_limit F) i
  unfold M
  nlinarith

theorem three_limit (i : ℕ) :
    F.three i ≤ energy b^2+2*M (energy b) := by
  obtain ⟨n,hn⟩ := F.start
  have ha := accum F.next i
  have h₀ := surface_sum F n
  have hi := surface_sum F i
  omega

theorem three_clear {i : ℕ} (hi : J (energy b) ≤ i+1) :
    F.three i = 0 := by
  apply zero_from F.decreaseThree (three_limit F _)
  unfold J at hi
  unfold M
  nlinarith

theorem resolution_clear {m : ℕ} (hm : 2 * J (energy b) ≤ m)
    {i : ℕ} (hi : i ≤ 2) :
    F.three (m - (J (energy b) - 2 + i) - 1) = 0 ∧
    F.surface (m - (J (energy b) - 2 + i) - 1) = 0 := by
  have h : 3 * energy b + 3 ≤ J (energy b) := by unfold J; omega
  exact ⟨three_clear F (by omega),surface_clear F (by omega)⟩

theorem lower_cost {m : ℕ} (hb : b.sum = 0) (h : m < 2 * J (energy b)) :
    2*m < 9*(plusSum b)^4 + 18*(plusSum b)^2 + 12 := by
  have hx := balanced_bound hb
  have he := Nat.pow_le_pow_left hx 2
  unfold J at h
  nlinarith

end QuadricRead
