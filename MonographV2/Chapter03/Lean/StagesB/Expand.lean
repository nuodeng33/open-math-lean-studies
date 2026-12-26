module

public import StagesB.Decompose

/-! Return from the compressed polynomial variable to X. Degree offsets
0,1,2,3 distinguish the four components without dropping any mixed contribution. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial
noncomputable section
set_option maxHeartbeats 1400000

variable {R : Type} [CommRing R]

def draw : D₂ R[X] →+* D₂ R[X] :=
  transform (expand R 4).toRingHom X (X^2)

lemma draw_quad (a b c d : R[X]) :
    draw (quad a b c d) = quad (expand R 4 a) (X * expand R 4 b)
      (X^2 * expand R 4 c) (X^3 * expand R 4 d) := by
  have hx : (X : R[X])*X^2 = X^3 := by ring
  change quad (expand R 4 a) (X * expand R 4 b)
      (X^2 * expand R 4 c) (X*X^2 * expand R 4 d) = _
  rw [hx]

lemma draw_offset (q : D₂ R[X]) (i : ℕ) (hi : i < 4) :
    atIndex i (draw q) = X^i * expand R 4 (atIndex i q) := by
  rw [← unpack q,draw_quad]
  interval_cases i
  · rw [pow_zero,one_mul];rfl
  · rw [pow_one];rfl
  · rfl
  rfl

lemma coeff_draw (q : D₂ R[X]) (n : ℕ) :
    (atIndex (n%4) (draw q)).coeff n = (atIndex (n%4) q).coeff (n/4) := by
  rw [draw_offset _ _ (by omega)]
  have h (p : R[X]) (k : ℕ) :
      (X^k * expand R 4 p).coeff (n/4*4+k) = p.coeff (n/4) := by
    rw [coeff_X_pow_mul,coeff_expand_mul (by decide)]
  have he := h (atIndex (n%4) q) (n%4)
  rwa [show n/4*4+n%4=n by omega] at he

end
end MultiplicationBudget.StagesB
