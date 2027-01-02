import NoLossTwist
import NoLossWindow
import Mathlib.Algebra.Polynomial.Eval.Algebra

noncomputable section
namespace NoLoss
open Polynomial

abbrev Rows (R : Type*) [CommRing R] := Polynomial (Polynomial R)

variable {R : Type*} [CommRing R] {d D a : ℕ} {h : R}

/-- The inner variable is z and the outer one is ξ. -/
def read (h : R) : Rows R →+* R :=
  (evalRingHom (-h)).comp (evalRingHom (0 : R[X]))

/-- A class from large codimension. Its restrictions vanish only modulo z^(d+1). -/
theorem high (hx : (-h)^(d+1) = 0) (P : Rows R) (H : R[X]) (b : ℕ)
    (hz : ∀ n : ℕ, b ≤ n → X^(d+1) ∣ P.eval (H * (n : R[X]))) :
    read h P = 0 := by
  let φ := evalRingHom (-h)
  have e : (P.map φ).eval 0 = 0 := by
    apply recover _ (φ H) b
    intro i hi
    obtain ⟨Q, hQ⟩ := hz i hi
    rw [eval_map, ← map_natCast φ, ← map_mul, eval₂_hom, hQ, map_mul, map_pow]
    have hx' : φ X ^ (d+1) = 0 := by simpa [φ] using hx
    rw [hx', zero_mul]
  rw [eval_map, ← map_zero φ, eval₂_hom] at e
  exact e

/-- Additive generators and ideal closure coming from boundary support. -/
inductive Lost (d : ℕ) (h : R) (w : Chern D a (X + C h)) : Rows R → Prop
  | base : Lost d h w (C (X^(d+1)))
  | axis : Lost d h w X
  | own (i : ℕ) (pos : 0 < i) (bd : i ≤ D) : Lost d h w (C (w.v i))
  | mark : Lost d h w (C (((D*a+1 : ℕ) : R[X]) * (X + C h)))
  | large (P : Rows R) (H : R[X]) (b : ℕ)
      (hz : ∀ n : ℕ, b ≤ n → X^(d+1) ∣ P.eval (H * (n : R[X]))) : Lost d h w P
  | plus {P Q} (p : Lost d h w P) (q : Lost d h w Q) : Lost d h w (P + Q)
  | times {P} (Q : Rows R) (p : Lost d h w P) : Lost d h w (Q * P)

theorem zero_of_lost (hx : h^(d+1) = 0) {w : Chern D a (X + C h)}
    {P : Rows R} (p : Lost d h w P) : read h P = 0 := by
  have hx' : (-h)^(d+1) = 0 := by rw [neg_pow, hx, mul_zero]
  induction p with
  | base => simp [read,hx']
  | axis => simp [read]
  | own i hi he =>
    have e := w.positive (evalRingHom (-h)) (by simp) i hi he
    simpa [read] using e
  | mark => simp [read]
  | large P H b hz => exact high hx' P H b hz
  | plus _ _ u v => rw [map_add, u, v, add_zero]
  | times _ _ u => rw [map_mul, u, mul_zero]

end NoLoss
