import CrossRayZero

namespace CrossRay

def branch (a : Kind) : List ℕ :=
  (turns a).flatMap (fun r => List.replicate (Nat.gcd (total a) r) (ram a r))

def height (xs : List ℕ) := (xs.map (fun n => n-2)).sum

def Regular (m : ℕ) : List ℕ → List ℕ → Prop
  | [], zs => zs = []
  | _::_, [] => False
  | e::es, j::js => m*e ≤ j + 2*m ∧ Regular m es js

theorem branch_count (a : Kind) : height (branch a) = debit a := by
  cases a <;> decide

theorem one_order {e j m : ℕ} (h : m*e ≤ j + 2*m) :
    m*(e-2) ≤ j := by
  rw [Nat.mul_sub, Nat.mul_comm m 2]
  omega

theorem many_orders {es js : List ℕ} {m : ℕ} (h : Regular m es js) :
    m*height es ≤ js.sum := by
  induction es generalizing js with
  | nil =>
    simp [height]
  | cons e es ih =>
    cases js with
    | nil => exact False.elim h
    | cons j js =>
      obtain ⟨b,c⟩ := h
      have x := one_order b
      have y := ih c
      change m * ((e-2) + height es) ≤ j + js.sum
      rw [Nat.mul_add]
      exact Nat.add_le_add x y

theorem shortage (a : Kind) {m : ℕ} (hm : 0 < m)
    {js : List ℕ} (loc : Regular m (branch a) js) :
    m*coverDegree a < js.sum := by
  have e := many_orders loc
  rw [branch_count,(data a).2.2.1,Nat.mul_add] at e
  have pos := Nat.mul_pos hm (data a).2.2.2
  omega

theorem vanish (a : Kind) {m : ℕ} (hm : 0 < m) :
    ¬ ∃ js, Regular m (branch a) js ∧ js.sum ≤ m*coverDegree a := by
  rintro ⟨js,h,w⟩
  exact Nat.not_le.mpr (shortage a hm h) w

end CrossRay
