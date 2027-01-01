import OFFrames

namespace OddFlags

variable {A : Type} [Ring A]

def jump (B : Mat A) : A := B 0 0 + B 1 1

def firstPower (x y : Mat A) : ℕ → Mat A
  | 0 => 0
  | p+1 => firstPower x y p * x + x^p * y

def dualPower (x y : Mat A) : ℕ → Mat A × Mat A
  | 0 => (1,0)
  | p+1 => differential (dualPower x y p) (x,y)

theorem readout (x y : Mat A) (p : ℕ) :
    dualPower x y p = (x^p, firstPower x y p) := by
  induction p with
  | zero => simp [dualPower,firstPower]
  | succ p ih =>
    rw [dualPower, ih, pow_succ, firstPower]
    simp [differential, add_comm]

theorem upper_pow (x r y : A) (p : ℕ) :
    (upper x r y ^ p) 0 0 = x^p ∧
    (upper x r y ^ p) 1 0 = 0 ∧
    (upper x r y ^ p) 1 1 = y^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, product _ _ 0 0, product _ _ 1 0, product _ _ 1 1]
    rw [ih.1, ih.2.1, ih.2.2, pow_succ, pow_succ]
    simp [upper]

theorem corner (K r I : A) (J : Mat A) (p : ℕ) :
    firstPower (upper K r I) J p 1 0 = (upper I (J 1 0) K ^ p) 0 1 := by
  induction p with
  | zero => simp [firstPower]
  | succ p ih =>
    rw [firstPower, Matrix.add_apply, product _ _ 1 0, product _ _ 1 0, ih,
      (upper_pow K r I p).2.1, (upper_pow K r I p).2.2,
      pow_succ (upper I (J 1 0) K), product _ _ 0 1, (upper_pow I (J 1 0) K p).1]
    simp [upper, add_comm]

theorem transfer (a B f b K r I : A) (J : Mat A) (p : ℕ) :
    jump (differential (upper 0 f 0, upper a b B) (dualPower (upper K r I) J p)).2 =
    jump (first a B f * (upper I (J 1 0) K)^p) := by
  rw [readout]
  change jump (upper 0 f 0 * firstPower (upper K r I) J p +
    upper a b B * upper K r I ^ p) = _
  unfold jump
  rw [Matrix.add_apply, Matrix.add_apply, product _ _ 0 0, product _ _ 0 0,
    product _ _ 1 1, product _ _ 1 1, product _ _ 0 0, product _ _ 1 1, corner,
    (upper_pow K r I p).1, (upper_pow K r I p).2.1, (upper_pow K r I p).2.2,
    (upper_pow I (J 1 0) K p).1, (upper_pow I (J 1 0) K p).2.2]
  simp [upper, first, add_comm, add_left_comm]

end OddFlags
