import VolumeWreathTower
import VolumeWreathReal

/-! Width and weight of the final ordered product. -/
noncomputable section
namespace VolumeWreath.Palette

def top : ℕ → Palette → Palette
  | 0, p => p
  | n+1, p => top n p.step

def width : ℕ → Palette → ℕ
  | 0, p => p.r
  | n+1, p => width n p.step * (p.r+1)

variable {p : Palette}

theorem scale (n : ℕ) (f : p.A → ℕ) (b : ℕ) :
    total n p (fun x => f x * b) = total n p f * b := by
  induction n generalizing p with
  | zero =>
    simp [total, pay, Finset.sum_mul, Nat.mul_assoc]
  | succ n ih =>
    rw [total, total, ← ih]
    congr 1
    funext x
    simp [expand, pay, Finset.sum_mul, Nat.mul_assoc]

theorem slots (n : ℕ) (p : Palette) : total n p (fun _ => 1) = width n p := by
  induction n generalizing p with
  | zero => simp [total, pay, size, width]
  | succ n ih =>
    rw [total, width, ← ih, ← scale]
    congr 1
    funext x
    simp [expand, pay]
    exact size (p := p) (k := p.r+1) x

theorem degree (n : ℕ) (p : Palette) :
    total n p p.grade = (top n p).r * (top n p).a := by
  induction n generalizing p with
  | zero => exact volume_weight
  | succ n ih => exact ih p.step

theorem room (n : ℕ) (p : Palette) :
    (top n p).r * (top n p).a ≤ width n p * (p.a+n) := by
  induction n generalizing p with
  | zero => exact le_refl _
  | succ n ih =>
    rw [top, width, Nat.mul_assoc]
    apply le_trans (ih p.step)
    apply Nat.mul_le_mul_left
    change (p.r+1)*p.a+1+n ≤ _
    rw [Nat.mul_add, Nat.mul_comm (p.r+1) (n+1), Nat.mul_add (n+1), Nat.mul_one]
    omega

theorem top_parity (n : ℕ) (c : p.RealForm) :
    (top n p).a % 2 = (p.a+n) % 2 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [top, ih c.step]
    have h := c.parity
    omega

theorem total_even (n : ℕ) (c : p.RealForm) :
    total n p p.grade % 2 = 0 := by
  induction n generalizing p with
  | zero => rw [degree]; exact c.even
  | succ n ih => exact ih c.step

end VolumeWreath.Palette
