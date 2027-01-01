import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Trace

namespace KSSeven

abbrev J := Fin 14
abbrev Mat := Matrix J J ℤ

def T : Mat := Matrix.of fun i j =>
  match (i.val,j.val) with
  | (1,0) => 1
  | (3,2) => 1
  | (4,3) => 1
  | (5,4) => 1
  | (6,5) => 1
  | (7,1) => 1
  | (8,6) => 1
  | (8,7) => 1
  | (10,1) => 1
  | (10,9) => 1
  | (11,10) => 1
  | (12,6) => 1
  | (12,11) => 1
  | (13,12) => 1
  | _ => 0

def D : Mat := Matrix.of fun i j =>
  match (i.val,j.val) with
  | (0,9) => -1
  | (1,7) => 1
  | (1,10) => -1
  | (2,0) => 1
  | (3,0) => -1
  | (3,1) => 1
  | (3,9) => 1
  | (4,1) => -1
  | (4,10) => 1
  | (5,7) => -1
  | (5,11) => 1
  | (6,8) => -1
  | (6,12) => 1
  | (7,8) => 1
  | (7,11) => -1
  | (8,12) => -1
  | (8,13) => 1
  | (9,7) => -1
  | (10,7) => 1
  | (10,11) => -1
  | (11,8) => 1
  | (11,12) => -1
  | _ => 0


def keeps {R : Type} [Zero R] (W : Matrix J J R) : Prop :=
  ∀ i j, i.val < 7 → 7 ≤ j.val → W i j = 0

def crosses {R : Type} [Zero R] (W : Matrix J J R) : Prop :=
  ∀ i j, i.val < 7 ∨ 7 ≤ j.val → W i j = 0

theorem invariant : keeps T := by
  have h : ∀ i j : Fin 14,
      (if i.val < 7 ∧ 7 ≤ j.val then T i j else 0) = (0:ℤ) := by decide +kernel
  intro i j hi hj
  simpa [hi,hj] using h i j

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem tangent : crosses (D*T - T*D) := by
  have h : ∀ i j : Fin 14,
      (if i.val < 7 ∨ 7 ≤ j.val then (D*T - T*D) i j else 0) = (0:ℤ) := by decide +kernel
  intro i j hij
  simpa only [ite_eq_left hij] using h i j

end KSSeven