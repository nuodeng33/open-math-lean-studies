import ConeActionMeasure

namespace ConeAction

variable {V : Type*}

def charge (H : V → ℝ) (p : V × V) := H p.1 - H p.2
def turn (p : V × V) := (p.2, p.1)
def current (H : V → ℝ) (s : List (V × V)) := (s.map (charge H)).sum

theorem turn_neg (H : V → ℝ) (p : V × V) : charge H (turn p) = -charge H p :=
  (neg_sub (H p.1) (H p.2)).symm

theorem zero_jump (H : V → ℝ) (p : V) : charge H (p, p) = 0 := sub_self _

theorem join (H : V → ℝ) (s t : List (V × V)) :
    current H (s ++ t) = current H s + current H t := by
  simp [current]

theorem cons_charge (H : V → ℝ) (p : V × V) (s : List (V × V)) :
    current H (p :: s) = charge H p + current H s := by
  simp [current]

theorem reversal (H : V → ℝ) (s : List (V × V)) :
    current H (s.map turn) = -current H s := by
  induction s with
  | nil => simp [current]
  | cons p s ih =>
    rw [List.map_cons, cons_charge, ih, turn_neg, cons_charge]
    ring

theorem pair_off (H : V → ℝ) {all outer inner : List (V × V)}
    (h : all.Perm (outer ++ inner ++ inner.map turn)) :
    current H all = current H outer := by
  have he : current H all = current H (outer ++ inner ++ inner.map turn) :=
    (h.map (charge H)).sum_eq
  rw [he, join, join, reversal]
  ring

end ConeAction
