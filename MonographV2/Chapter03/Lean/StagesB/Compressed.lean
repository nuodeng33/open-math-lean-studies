module

public import StagesB.Atoms

/-! Four-column coordinates in Z = X^4. The mixed components of C and D
are respectively constant and affine in Z. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial OrderedB AffineB
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 48000

variable {R : Type} [CommRing R] (x : Labels R)

def oct4 : D₂ R[X] := quad
  (X^2+C (x 1)*X+C (x 0))
  (C (x 13)*X+C (x 14))
  (C (x 21)*X+C (x 22))
  (C (x 29))

def twelve4 : D₂ R[X] := quad
  (X^3+C (x 4)*X^2+C (x 3)*X+C (x 2))
  (C (x 15)*X^2+C (x 16)*X+C (x 17))
  (C (x 23)*X^2+C (x 24)*X+C (x 25))
  (C (seventh x)*X+C (x 30))

def low4 (a b c d : R) : D₂ R[X] := quad (C a+C b*X) (C c) (C d) 0
def u4 := low4 (x 6) (x 7) (x 18) (x 26)
def v4 := low4 (x 8) (x 9) (x 19) (x 27)
def r4 := low4 (x 11) (x 12) (x 20) (x 28)

def scalar (a : R) : D₂ R[X] := quad (C a) 0 0 0

def short := twelve4 x * (oct4 x * (twelve4 x + scalar (x 5)*oct4 x + u4 x) + v4 x)
  + scalar (x 10)*oct4 x + r4 x

lemma scalar_draw (a : R) : draw (scalar a) = scalar a := by
  rw [scalar,draw_quad]
  simp

lemma atom_zero (i : Fin 31) (h : color i = 0) :
    jet (C (weighted x i)) = scalar (x i) := by
  rw [tag_label,h,tag_zero]
  rfl

lemma atom_one (i : Fin 31) (h : color i = 1) :
    jet (C (weighted x i)) = quad 0 (C (x i)) 0 0 := by
  rw [tag_label,h,tag_one]

lemma atom_two (i : Fin 31) (h : color i = 2) :
    jet (C (weighted x i)) = quad 0 0 (C (x i)) 0 := by
  rw [tag_label,h,tag_two]

lemma atom_three (i : Fin 31) (h : color i = 3) :
    jet (C (weighted x i)) = quad 0 0 0 (C (x i)) := by
  rw [tag_label,h,tag_three]

lemma compressed_low (a b c d : Fin 31) (ha : color a = 0) (hb : color b = 0)
    (hc : color c = 1) (hd : color d = 2) :
    jet (lin4 (weighted x c) (weighted x d) (weighted x b) + C (weighted x a)) =
      draw (low4 (x a) (x b) (x c) (x d)) := by
  simp only [lin4,lin2,map_add,map_mul,lifted,jet_X,constant_embed,
    atom_zero x a ha,atom_zero x b hb,atom_one x c hc,atom_two x d hd,
    scalar,low4,draw_quad]
  apply quad_ext <;> simp
  ring

end
end MultiplicationBudget.StagesB
