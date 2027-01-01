import SevenData

namespace KSSeven

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def basis : Mat := Matrix.of fun i j =>
  match (i.val,j.val) with
  | (0,2) => -1
  | (1,0) => 1
  | (1,3) => -1
  | (2,7) => 1
  | (3,2) => 1
  | (3,8) => 1
  | (4,3) => 1
  | (4,9) => 1
  | (5,0) => -1
  | (5,4) => 1
  | (5,10) => 1
  | (6,1) => -1
  | (6,5) => 1
  | (6,11) => 1
  | (7,1) => 1
  | (7,4) => -1
  | (8,5) => -1
  | (8,6) => 1
  | (8,12) => 1
  | (9,0) => -1
  | (10,0) => 1
  | (10,4) => -1
  | (11,1) => 1
  | (11,5) => -1
  | (12,12) => 1
  | (13,13) => 1
  | _ => 0

def reverseBasis : Mat := Matrix.of fun i j =>
  match (i.val,j.val) with
  | (0,9) => -1
  | (1,7) => 1
  | (1,9) => -1
  | (1,10) => -1
  | (2,0) => -1
  | (3,1) => -1
  | (3,9) => -1
  | (4,9) => -1
  | (4,10) => -1
  | (5,7) => 1
  | (5,9) => -1
  | (5,10) => -1
  | (5,11) => -1
  | (6,7) => 1
  | (6,8) => 1
  | (6,9) => -1
  | (6,10) => -1
  | (6,11) => -1
  | (6,12) => -1
  | (7,2) => 1
  | (8,0) => 1
  | (8,3) => 1
  | (9,1) => 1
  | (9,4) => 1
  | (9,9) => 1
  | (10,5) => 1
  | (10,10) => 1
  | (11,6) => 1
  | (11,11) => 1
  | (12,12) => 1
  | (13,13) => 1
  | _ => 0


def jordan : Mat := Matrix.of fun i j =>
  if i.val = j.val + 1 ∧ i.val ≠ 2 ∧ i.val ≠ 7 then 1 else 0

theorem left_test : basis * reverseBasis = (1:Mat) := by
  have h : ∀ i j : Fin 14, (basis * reverseBasis) i j - (1:Mat) i j = (0 : ℤ) := by decide +kernel
  exact Matrix.ext fun i j => sub_eq_zero.mp (h i j)

theorem right_test : reverseBasis * basis = (1:Mat) := by
  have h : ∀ i j : Fin 14, (reverseBasis * basis) i j - (1:Mat) i j = (0 : ℤ) := by decide +kernel
  exact Matrix.ext fun i j => sub_eq_zero.mp (h i j)

theorem chain_test : T * basis = (basis * jordan) := by
  have h : ∀ i j : Fin 14, (T * basis) i j - (basis * jordan) i j = (0 : ℤ) := by decide +kernel
  exact Matrix.ext fun i j => sub_eq_zero.mp (h i j)

end KSSeven