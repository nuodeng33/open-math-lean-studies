import BoxCharge
import Mathlib.Tactic.LinearCombination

namespace KSBox

variable {S : ℤ → Prop}

def GeometricBound (S : ℤ → Prop) (m j : ℤ) : Prop :=
  ∀ z, S z → 4*m ∣ 2*((2*j+2)*m+1)*z

theorem factor (m j n : ℤ) (h : 4*m ∣ 2*((2*j+2)*m+1)*(2*n)) :
    m ∣ n := by
  obtain ⟨t,ht⟩ := h
  use t - (2*j+2)*n
  apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
  linear_combination ht

theorem lower_bound (T : Transfer S) (b : ℕ) (M : T.D b) (m j n : ℤ)
    (h : ∀ g : Word b, g ≠ zero b → Reflects (T.L b M g))
    (ht : T.L b M (zero b) = (total (b+1) (fun _ => n) : ℚ))
    (geo : GeometricBound S m j) : m ∣ n :=
  factor m j n (geo _ (charge T b M n h ht))

theorem atLeast (n m d : ℤ) (hd : -d ≤ n ∧ n ≤ d)
    (hn : n ≠ 0) (dv : m ∣ n) : m ≤ d := by
  rcases lt_or_gt_of_ne hn with e|e
  · have dn : m ∣ -n := by
      obtain ⟨t,ht⟩ := dv
      exact ⟨-t,by rw [ht,mul_neg]⟩
    have h₁ := Int.le_of_dvd (show 0 < -n by omega) dn
    omega
  · exact le_trans (Int.le_of_dvd e dv) hd.2

def degree : List (ℕ × Bool) → ℤ
  | [] => 0
  | (d,_)::L => d + degree L

def oriented : List (ℕ × Bool) → ℤ
  | [] => 0
  | (d,p)::L => (if p then (d : ℤ) else -(d : ℤ)) + oriented L

theorem interval (L : List (ℕ × Bool)) : -degree L ≤ oriented L ∧ oriented L ≤ degree L := by
  induction L with
  | nil => simp [degree,oriented]
  | cons h L ih =>
    rcases h with ⟨d,p⟩
    simp only [degree,oriented]
    split <;> omega

theorem price (T : Transfer S) (b : ℕ) (M : T.D b) (m j : ℤ) (L : List (ℕ × Bool))
    (h : ∀ g : Word b, g ≠ zero b → Reflects (T.L b M g))
    (ht : T.L b M (zero b) = (total (b+1) (fun _ => oriented L) : ℚ))
    (geo : GeometricBound S m j) (nz : oriented L ≠ 0) :
    S (2 * oriented L) ∧ m ∣ oriented L ∧ m ≤ degree L ∧
      (degree L ≤ m → degree L = m) := by
  have a := lower_bound T b M m j (oriented L) h ht geo
  have d := atLeast _ _ _ (interval L) nz a
  exact ⟨charge T b M (oriented L) h ht,a,d,fun u => le_antisymm u d⟩

end KSBox