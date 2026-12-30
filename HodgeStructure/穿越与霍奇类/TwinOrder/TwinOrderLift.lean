import TwinOrderTri

namespace TwinOrder

def powr : Group → ℕ
  | .a => 11
  | .b => 6

def mult : Group → ℕ
  | .a => 7
  | .b => 8

def lift (g : Group) (z sign : ℕ) :=
  (2 * powr g * z + p g * sign) % (2*p g)

def rx : Group → ℕ → ℕ
  | .a, _ => lift .a 2 0
  | .b, 1 => lift .b (19 - 2) 0
  | .b, _ => lift .b 7 0

def ry : Group → ℕ → ℕ
  | .a, _ => lift .a (7 - 2) 1
  | .b, 1 => lift .b (7 - 1 + 4) 1
  | .b, _ => lift .b 1 1

def atInf (g : Group) (j : ℕ) := p g - 2*j

def xy (g : Group) (j : ℕ) (f : Group → ℕ → ℕ) :=
  atInf g j * f g j % (2*p g)

def useful (g : Group) (j : ℕ) : Prop :=
  lift g (mult g) 1 = 1 ∧ Nat.gcd (2*p g) (atInf g j) = 1 ∧
  0 < xy g j rx ∧ 0 < xy g j ry ∧
  xy g j rx + xy g j ry = atInf g j ∧
  p g - 3 < 2*p g - (1 + atInf g j)

theorem lifted {g : Group} {j : ℕ} (h : 0 < j) (lt : j < start g) :
    useful g j := by
  cases g
  · have hj : j = 1 := by simp only [start] at lt; omega
    subst j
    unfold useful
    decide
  · have hj : j = 1 ∨ j = 2 := by simp only [start] at lt; omega
    rcases hj with rfl | rfl <;> unfold useful <;> decide

def second (g : Group) (j m : ℕ) : Prop :=
  ∃ k, m*(2*p g) ≤ k + m * (1+xy g j rx+xy g j ry) ∧ k ≤ m*(p g-3)

theorem second_forbidden {g : Group} {j m : ℕ}
    (h : 0 < j) (lt : j < start g) (hm : 0 < m) : ¬second g j m := by
  obtain ⟨_,_,_,_,e,l⟩ := lifted h lt
  have y := Nat.mul_lt_mul_of_pos_left l hm
  rw [Nat.mul_sub m (2*p g) (1+atInf g j)] at y
  rintro ⟨k,r,s⟩
  rw [Nat.add_assoc, e] at r
  omega

theorem left_over {g : Group} {t : Tri g} {m n : ℕ} (hm : 0 < m)
    (h : survives g t m) (hn : 0 < n)
    (u : t.a = t.b → second g t.a n) : special g t := by
  rcases dichotomy hm h with k | ⟨e,b⟩
  · exact k
  · exact False.elim (second_forbidden t.ha (e ▸ b) hn (u e))

end TwinOrder
