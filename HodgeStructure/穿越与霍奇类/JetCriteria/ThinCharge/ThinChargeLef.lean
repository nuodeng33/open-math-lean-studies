import ThinChargeGrade

/-! Hard Lefschetz as two rank-free statements about homogeneous columns.
The integer grading need not be bounded in advance. -/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

variable {X : Type} [Fintype X] [DecidableEq X]

def Pure (u : X → ℤ) (j : ℤ) (x : Matrix X Unit ℂ) :=
   Moves u (fun _ => j) x 0

omit [Fintype X] in
theorem basis_pure (u : X → ℤ) (i : X) :
    Pure u (u i) (Matrix.single i () 1) := by
  intro k j h
  by_cases e : i=k
  · simp [e]
  · simp [e] at h

omit [DecidableEq X] in
theorem pure_move {T : Matrix X X ℂ} {u : X → ℤ} {l j : ℤ}
    {x : Matrix X Unit ℂ} (e : Moves u u T l) (f : Pure u j x) :
    Pure u (j+l) (T*x) := by
  intro i k h
  have q := e.mul f i k h
  simpa only [add_zero] using q

structure Lef (u : X → ℤ) (d : ℤ) (L : Matrix X X ℂ) : Prop where
  step : Moves u u L 2
  inj (i : ℕ) (x : Matrix X Unit ℂ) :
    Pure u (d-i) x → L^i*x = 0 → x = 0
  surj (i : ℕ) (x : Matrix X Unit ℂ) :
    Pure u (d+i) x → ∃ y, Pure u (d-i) y ∧ L^i*y = x

variable {u : X → ℤ} {d : ℤ} {L : Matrix X X ℂ}

theorem shift_pow (h : Lef u d L) (m : ℕ) :
    Moves u u (L^m) (2*(m : ℤ)) := by
  induction m with
  | zero => simpa only [pow_zero, Nat.cast_zero, mul_zero] using moves_id u
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul h.step

theorem inject_below (h : Lef u d L) {j : ℤ}
    (m : ℕ) (hj : j + m ≤ d) (x : Matrix X Unit ℂ)
    (hx : Pure u j x) (hz : L^m*x = 0) : x = 0 := by
  let n := (d-j).toNat
  have e : j = d-n := by dsimp only [n]; omega
  have e' : n = n - m + m := by dsimp only [n]; omega
  apply h.inj n x (e ▸ hx)
  rw [e', pow_add, Matrix.mul_assoc, hz, Matrix.mul_zero]

end ThinCharge.Packet
