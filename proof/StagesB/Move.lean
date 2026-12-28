module

public import StagesB.Exchange
public import StagesB.Translate

/-! The two translation variables on the ordered affine source. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 48000

variable {R : Type} [CommRing R] (x : Labels R) (s t : R)

def move : Labels R :=
  ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,
    x 13+s*(2),x 14+s*((x 1)),x 15+s*(3),x 16+s*(2*(x 4)),x 17+s*((x 3)),x 18+s*((x 7)),x 19+s*((x 9)),x 20+s*((x 12)),
    x 21+t*(2),x 22+t*((x 1)),x 23+t*(3),x 24+t*(2*(x 4)),x 25+t*((x 3)),x 26+t*((x 7)),x 27+t*((x 9)),x 28+t*((x 12)),
    (x 29)+t*(x 13)+s*(x 21)+2*s*t,
    (x 30)+t*(x 16)+s*(x 24)+2*(x 4)*s*t]

lemma move_back : move (move x s t) (-s) (-t) = x := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change x 13+s*(2)+(-s)*(2) = x 13
    ring
  · change x 14+s*((x 1))+(-s)*((x 1)) = x 14
    ring
  · change x 15+s*(3)+(-s)*(3) = x 15
    ring
  · change x 16+s*(2*(x 4))+(-s)*(2*(x 4)) = x 16
    ring
  · change x 17+s*((x 3))+(-s)*((x 3)) = x 17
    ring
  · change x 18+s*((x 7))+(-s)*((x 7)) = x 18
    ring
  · change x 19+s*((x 9))+(-s)*((x 9)) = x 19
    ring
  · change x 20+s*((x 12))+(-s)*((x 12)) = x 20
    ring
  · change x 21+t*(2)+(-t)*(2) = x 21
    ring
  · change x 22+t*((x 1))+(-t)*((x 1)) = x 22
    ring
  · change x 23+t*(3)+(-t)*(3) = x 23
    ring
  · change x 24+t*(2*(x 4))+(-t)*(2*(x 4)) = x 24
    ring
  · change x 25+t*((x 3))+(-t)*((x 3)) = x 25
    ring
  · change x 26+t*((x 7))+(-t)*((x 7)) = x 26
    ring
  · change x 27+t*((x 9))+(-t)*((x 9)) = x 27
    ring
  · change x 28+t*((x 12))+(-t)*((x 12)) = x 28
    ring
  · change ((x 29)+t*(x 13)+s*(x 21)+2*s*t)+(-t)*(x 13+s*(2))+(-s)*(x 21+t*(2))+2*(-s)*(-t) = x 29
    ring
  · change ((x 30)+t*(x 16)+s*(x 24)+2*(x 4)*s*t)+(-t)*(x 16+s*(2*(x 4)))+(-s)*(x 24+t*(2*(x 4)))+2*(x 4)*(-s)*(-t) = x 30
    ring

lemma seventh_move :
    seventh (move x s t) = seventh x + 2*t*x 15 + 2*s*x 23 + 6*s*t := by
  change ((x 29)+t*(x 13)+s*(x 21)+2*s*t) + (x 21+t*(2))*(x 15+s*(3)) +
    (x 13+s*(2))*(x 23+t*(3)) - 2*(x 21+t*(2))*(x 13+s*(2)) = _
  rw [seventh]
  ring

lemma low_shift (a b c d : R) :
    low4 a b (c+s*b) (d+t*b) = slide s t (low4 a b c d) := by
  apply quad_ext <;> simp [slide_eq,shift,low4,derivative_mul]

lemma oct_shift : oct4 (move x s t) = slide s t (oct4 x) := by
  change quad (X^2+C (x 1)*X+C (x 0))
    (C (x 13+s*2)*X+C (x 14+s*x 1))
    (C (x 21+t*2)*X+C (x 22+t*x 1))
    (C (x 29+t*x 13+s*x 21+2*s*t)) = _
  apply quad_ext <;> simp [oct4,slide_eq,shift,derivative_mul,map_ofNat] <;> ring

lemma twelve_shift : twelve4 (move x s t) = slide s t (twelve4 x) := by
  rw [twelve4,seventh_move]
  change quad (X^3+C (x 4)*X^2+C (x 3)*X+C (x 2))
    (C (x 15+s*3)*X^2+C (x 16+s*(2*x 4))*X+C (x 17+s*x 3))
    (C (x 23+t*3)*X^2+C (x 24+t*(2*x 4))*X+C (x 25+t*x 3))
    (C (seventh x + 2*t*x 15 + 2*s*x 23 + 6*s*t)*X+
      C (x 30+t*x 16+s*x 24+2*x 4*s*t)) = _
  apply quad_ext <;> simp [twelve4,slide_eq,shift,derivative_mul,map_ofNat] <;> ring

theorem short_move : short (move x s t) = slide s t (short x) := by
  have hu : u4 (move x s t) = slide s t (u4 x) := low_shift s t (x 6) (x 7) (x 18) (x 26)
  have hv : v4 (move x s t) = slide s t (v4 x) := low_shift s t (x 8) (x 9) (x 19) (x 27)
  have hr : r4 (move x s t) = slide s t (r4 x) := low_shift s t (x 11) (x 12) (x 20) (x 28)
  have ha : scalar (move x s t 5) = slide s t (scalar (x 5)) := (slide_scalar s t _).symm
  have hb : scalar (move x s t 10) = slide s t (scalar (x 10)) := (slide_scalar s t _).symm
  simp only [short,map_add,map_mul,oct_shift,twelve_shift,hu,hv,hr,ha,hb]

theorem H_move (j : Fin 31) :
    H (move x s t) j = (atIndex (j.val%4) (shift s t (short x))).coeff (j.val/4) := by
  rw [compressed,short_move,slide_eq]

end
end MultiplicationBudget.StagesB
