import TridentLayers
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

namespace Cross
variable {K B : Type*} [AddCommGroup K] [AddCommGroup B]

def step (f : K →+ K) (x : K) : K := x - f x

def delta (p q r : K →+ K) (x : K) : K :=
  step p (step q (step r x))

theorem step_add (p : K →+ K) (x y : K) :
    step p (x+y) = step p x+step p y := by
  rw [step,step,step,map_add,add_sub_add_comm]

theorem step_comm (p q : K →+ K) (h : Function.Commute p q) (x : K) :
    step p (step q x) = step q (step p x) := by
  simp only [step,map_sub,h x]
  abel

theorem delta_map (p q r : K →+ K) (a b c : B →+ B) (g : K →+ B)
    (hp : ∀ x, g (p x) = a (g x))
    (hq : ∀ x, g (q x) = b (g x))
    (hr : ∀ x, g (r x) = c (g x)) (x : K) :
    g (delta p q r x) = delta a b c (g x) := by
  simp only [delta,step,map_sub,hp,hq,hr]

end Cross
