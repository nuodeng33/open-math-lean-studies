import SevenData

namespace KSSeven

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def sq2 : Mat := Matrix.of fun i j =>
  match (i.val,j.val) with
  | (4,2) => 1
  | (5,3) => 1
  | (6,4) => 1
  | (7,0) => 1
  | (8,1) => 1
  | (8,5) => 1
  | (10,0) => 1
  | (11,1) => 1
  | (11,9) => 1
  | (12,5) => 1
  | (12,10) => 1
  | (13,6) => 1
  | (13,11) => 1
  | _ => 0

def sq3 : Mat := Matrix.of fun i j =>
  match (i.val,j.val) with
  | (5,2) => 1
  | (6,3) => 1
  | (8,0) => 1
  | (8,4) => 1
  | (11,0) => 1
  | (12,1) => 1
  | (12,4) => 1
  | (12,9) => 1
  | (13,5) => 1
  | (13,10) => 1
  | _ => 0

def sq4 : Mat := Matrix.of fun i j =>
  match (i.val,j.val) with
  | (6,2) => 1
  | (8,3) => 1
  | (12,0) => 1
  | (12,3) => 1
  | (13,1) => 1
  | (13,4) => 1
  | (13,9) => 1
  | _ => 0

def sq5 : Mat := Matrix.of fun i j =>
  match (i.val,j.val) with
  | (8,2) => 1
  | (12,2) => 1
  | (13,0) => 1
  | (13,3) => 1
  | _ => 0

def sq6 : Mat := Matrix.of fun i j =>
  match (i.val,j.val) with
  | (13,2) => 1
  | _ => 0

theorem power2 : T ^ 2 = sq2 := by
  rw [show 2 = 1+1 from rfl, pow_succ, pow_one]
  have h : ∀ a b : Fin 14, (T * T) a b - sq2 a b = (0:ℤ) := by decide +kernel
  exact Matrix.ext fun a b => sub_eq_zero.mp (h a b)

theorem power3 : T ^ 3 = sq3 := by
  rw [show 3 = 2+1 from rfl, pow_succ, power2]
  have h : ∀ a b : Fin 14, (sq2 * T) a b - sq3 a b = (0:ℤ) := by decide +kernel
  exact Matrix.ext fun a b => sub_eq_zero.mp (h a b)

theorem power4 : T ^ 4 = sq4 := by
  rw [show 4 = 3+1 from rfl, pow_succ, power3]
  have h : ∀ a b : Fin 14, (sq3 * T) a b - sq4 a b = (0:ℤ) := by decide +kernel
  exact Matrix.ext fun a b => sub_eq_zero.mp (h a b)

theorem power5 : T ^ 5 = sq5 := by
  rw [show 5 = 4+1 from rfl, pow_succ, power4]
  have h : ∀ a b : Fin 14, (sq4 * T) a b - sq5 a b = (0:ℤ) := by decide +kernel
  exact Matrix.ext fun a b => sub_eq_zero.mp (h a b)

theorem power6 : T ^ 6 = sq6 := by
  rw [show 6 = 5+1 from rfl, pow_succ, power5]
  have h : ∀ a b : Fin 14, (sq5 * T) a b - sq6 a b = (0:ℤ) := by decide +kernel
  exact Matrix.ext fun a b => sub_eq_zero.mp (h a b)

theorem power7 : T ^ 7 = (0 : Mat) := by
  rw [show 7 = 6+1 from rfl, pow_succ, power6]
  have h : ∀ a b : Fin 14, (sq6 * T) a b - (0 : Mat) a b = (0:ℤ) := by decide +kernel
  exact Matrix.ext fun a b => sub_eq_zero.mp (h a b)

theorem sixth_nonzero : T ^ 6 ≠ 0 := by
  rw [power6]
  have h : sq6 13 2 ≠ 0 := by decide +kernel
  intro he
  exact h (congrArg (fun M : Mat => M 13 2) he)

end KSSeven