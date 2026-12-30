namespace BranchMoment

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

def form (a b c x y : R) : R := ((a+c)*x-(b+c)*y)^2 + 4*a*b*x*y

def first (a b c x y : R) : R := -(a+c)*x-(b+c)*y

def second (a b c x y : R) : R :=
  -(a+c)^2*x^2-(b+c)^2*y^2-2*a*b*x*y

theorem moments (a b c x y : R) :
    (-2)*second a b c x y - (first a b c x y)^2 = form a b c x y := by
  unfold second first form
  grind

theorem axis_x (a b c : R) : form a b c 1 0 = (a+c)^2 := by
  unfold form
  grind

theorem axis_y (a b c : R) : form a b c 0 1 = (b+c)^2 := by
  unfold form
  grind

theorem axis_sum (a b c : R) : form a b c 1 1 = (a+b)^2 := by
  unfold form
  grind

theorem form_det (a b c d : R) (hd : d = -a-b-c) :
    4 * form a b c 1 0 * form a b c 0 1 -
      (form a b c 1 1 - form a b c 1 0 - form a b c 0 1)^2 = -16*a*b*c*d := by
  rw [axis_x, axis_y, axis_sum]
  grind

def disc (x y z : R) : R := x^2 + 4*y*z

theorem trace_lift (a b c d t : R) :
    ((1+t*a)+(1+t*d))^2-4*((1+t*a)*(1+t*d)-t*b*(t*c)) =
    t^2*disc (a-d) b c := by
  unfold disc
  grind

theorem commute_det (x y z X Y Z : R)
    (hxy : x*Y = X*y) (hyz : y*Z = Y*z) :
    4 * disc x y z * disc X Y Z -
      (disc (x+X) (y+Y) (z+Z) - disc x y z - disc X Y Z)^2 = 0 := by
  unfold disc
  grind

theorem cm_obstruction (a b c d x y z X Y Z : R)
    (hd : d = -a-b-c) (hne : -16*a*b*c*d ≠ 0)
    (hxy : x*Y = X*y) (hyz : y*Z = Y*z)
    (hx : disc x y z = -2*second a b c 1 0 - (first a b c 1 0)^2)
    (hy : disc X Y Z = -2*second a b c 0 1 - (first a b c 0 1)^2)
    (hs : disc (x+X) (y+Y) (z+Z) = -2*second a b c 1 1 - (first a b c 1 1)^2) :
    False := by
  rw [moments] at hx hy hs
  have h := commute_det x y z X Y Z hxy hyz
  rw [hx, hy, hs, form_det a b c d hd] at h
  exact hne h

end Ring

end BranchMoment
