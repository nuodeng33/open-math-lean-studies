namespace OneFactor

def centered (l x : Int) : Int := if 2*x < l then x else x-l

def sign (l x : Int) : Int := if 6*x < l then -1 else if 5*l < 6*x then 1 else 0

def triple (l x : Int) : Int := if 2*x < l then -1 else 1

def carry (l x : Int) : Int :=
  if 6*x < l then 0 else if 2*x < l then 1 else if 6*x < 5*l then -1 else 0

theorem reduction (l x y : Int) (hl : 0 < l) (hx : 0 < x) (hu : x < l)
    (h1 : 6*x ≠ l) (h2 : 2*x ≠ l) (h3 : 6*x ≠ 5*l)
    (hy : 2*y < l) (hn : -l < 2*y) (h : l ∣ 3*x-y) :
    3 * centered l x - y = l * carry l x := by
  obtain ⟨k,hk⟩ := h
  have kl : 0 ≤ k := by
    apply Classical.byContradiction
    intro bad
    have w := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ l by omega)
    grind
  have ku : k ≤ 3 := by
    apply Classical.byContradiction
    intro bad
    have w := Int.mul_le_mul_of_nonneg_left (show 4 ≤ k by omega) (show 0 ≤ l by omega)
    grind
  have kd : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  unfold centered carry
  rcases kd with h|h|h|h <;> subst k <;> grind

theorem pattern (l x : Int) (hx : 0 < x) (hu : x < l)
    (h2 : 2*x ≠ l) (h3 : 6*x ≠ 5*l) :
    sign l x - carry l x = triple l x ∧
    (sign l x = 0 ↔ carry l x ≠ 0) := by
  unfold sign carry triple
  grind

theorem triple_shape (l x : Int) :
    2*(2*x-l) - (2*(if 2*x < l then 2*x else 2*x-l)-l) = l * triple l x := by
  unfold triple
  split <;> omega

def eval (ds : List Int) : Int :=
  ds.foldr (fun d acc => d + 3*acc) 0

theorem append_last (ds : List Int) (d : Int) :
    eval (ds ++ [d]) = eval ds + d*3^ds.length := by
  induction ds with
  | nil => simp [eval]
  | cons a as ih =>
    unfold eval at *
    rw [List.length_cons, Int.pow_succ]
    simp only [List.cons_append, List.foldr_cons, ih]
    grind

theorem rotate (ds : List Int) (d : Int) :
    3*eval (ds++[d])-eval (d::ds) = (3^(ds.length+1)-1)*d := by
  rw [append_last, Int.pow_succ]
  simp only [eval,List.foldr_cons]
  grind

theorem balanced_digit (l x y D U : Int) (ds : List Int)
    (hl : 0 < l) (hx : 0 < x) (hu : x < l)
    (h1 : 6*x ≠ l) (h2 : 2*x ≠ l) (h3 : 6*x ≠ 5*l)
    (hy : 2*y < l) (hn : -l < 2*y) (h : l ∣ 3*x-y)
    (hU : 0 < U) (den : l*U = 3^(ds.length+1)-1)
    (before : eval (ds++[D]) = U*centered l x)
    (after : eval (D::ds) = U*y) : D = carry l x := by
  have a := rotate ds D
  rw [before, after, ←den] at a
  have b := reduction l x y hl hx hu h1 h2 h3 hy hn h
  have bp : U*(3*centered l x - y) = U*(l*carry l x) := congrArg (U*·) b
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.mul_pos hl hU))
  grind

end OneFactor
