import CFPower
import Mathlib.Algebra.Group.Hom.Defs

namespace ChainFill

variable {K G : Type} [AddCommGroup K] [AddCommGroup G]

def obs (g : G →+ G) (b : G →+ K) (L : K →+ G) (x : G × G × G) :
    G × G × G :=
  (g x.1 + x.2.2, L (b x.1) + (g x.2.1 - L (b x.2.1)) + x.2.2,
      -g (g x.2.1) - g x.2.2)

def err (x : G × G × G) : G := x.1 - x.2.1

def lower (g : G →+ G) (b : G →+ K) (L : K →+ G) (x : G) : G :=
  g x - L (b x)

theorem difference (g : G →+ G) (b : G →+ K) (L : K →+ G)
    (x : G × G × G) :
    err (obs g b L x) = lower g b L (err x) := by
  simp only [err, obs, lower, map_sub]
  abel

theorem trajectory (g : G →+ G) (b : G →+ K) (L : K →+ G)
    (x : G × G × G) (s : ℕ) :
    err ((obs g b L)^[s] x) = (lower g b L)^[s] (err x) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', difference, ih, Function.iterate_succ_apply']

theorem collapse (g : G →+ G) (b : G →+ K) (L : K →+ G)
    (x : G × G × G) (hx : err x = 0) :
    (obs g b L)^[2] x = (0,0,0) := by
  obtain ⟨x,y,z⟩ := x
  change x-y = 0 at hx
  obtain rfl := sub_eq_zero.mp hx
  have h1 : obs g b L (x,x,z) = (g x + z, g x + z, -g (g x + z)) := by
    simp [obs, map_add, sub_eq_add_neg]
    abel
  rw [Function.iterate_succ_apply, h1, Function.iterate_one]
  simp [obs]

def front (d : K →+ K) (b : G →+ K) (L : K →+ G) (x : K × G × G) :
    K × G × G := (d x.1 - b x.2.2, -L x.1, 0)

theorem shifted (d : K →+ K) (b : G →+ K) (L : K →+ G)
    (x : K × G × G) (s : ℕ) :
    (front d b L)^[s+2] x =
    (d^[s+1] (d x.1 - b x.2.2), -L (d^[s] (d x.1 - b x.2.2)), 0) := by
  induction s with
  | zero =>
    simp [Function.iterate_succ_apply, front]
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih]
    rw [Function.iterate_succ_apply' (d : K → K) (s+1)]
    simp [front]

theorem stabilized (g : G →+ G) (d : K →+ K) (b : G →+ K) (L : K →+ G)
    (x : G × G × G) (y : K × G × G) (s r : ℕ)
    (h : (lower g b L)^[s] (err x) = 0)
    (hd : ∀ z, (d : K → K)^[r] z = 0) :
    (obs g b L)^[2+s] x = (0,0,0) ∧
    (front d b L)^[r+2] y = (0,0,0) := by
  constructor
  · rw [Function.iterate_add_apply]
    exact collapse _ _ _ _ ((trajectory _ _ _ _ _).trans h)
  · rw [shifted, Function.iterate_succ_apply' (d : K → K), hd, map_zero, map_zero,
      neg_zero]

end ChainFill
