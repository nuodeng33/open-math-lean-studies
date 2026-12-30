namespace MarkedTwist

variable {R : Type} [Lean.Grind.CommRing R]

def cross (t u x y : R) : R := (u-1)*x - (t-1)*y

theorem twist (t u x y : R) :
    (1-t)*(x+t*y) + t*u*x = x + t*cross t u x y ∧
    (1-u)*(x+t*y) + t*u*y = y - cross t u x y := by
  unfold cross
  grind

theorem rank_one (t u : R) : 1 + cross t u t (-1) = t*u := by
  unfold cross
  grind

theorem principal (t u c : R) :
    cross t u ((t-1)*c) ((u-1)*c) = 0 := by
  unfold cross
  grind

theorem relation (t u x y : R) :
    x + t*cross t u x y + t*(y-cross t u x y) = x+t*y := by grind

end MarkedTwist
