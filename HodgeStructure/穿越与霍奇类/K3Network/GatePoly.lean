import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Basic

namespace KSReturn

def Co (R : Type) : ℕ → Type
  | 0 => R
  | k+1 => R × Co R k

variable {R S : Type} [CommRing R] [CommRing S]

def form (z a : R) : (m : ℕ) → Co R m → R
  | 0, c => c
  | k+1, (c,t) => c*z^(k+1) + a*form z a k t

def eval (u : R) : (m : ℕ) → Co R m → R
  | 0, c => c
  | k+1, (c,t) => c + u*eval u k t

def front : (m : ℕ) → Co R m → R
  | 0, c => c
  | _+1, (c,_) => c

theorem residual (f : R →+* S) (u : R) (hu : f u=0) (m : ℕ) (t : Co R m) :
    f (eval u m t) = f (front m t) := by
  cases m with
  | zero => rfl
  | succ k =>
    obtain ⟨x,y⟩ := t
    simp [eval,front,hu]

theorem specialize (f : R →+* S) (z a u : R) (hp : f a=f z*f u) (m : ℕ) (t : Co R m) :
    f (form z a m t) = (f z)^m * f (eval u m t) := by
  induction m with
  | zero => simp [form,eval]
  | succ k ih =>
    obtain ⟨x,y⟩ := t
    rw [form,eval,map_add,map_mul,map_mul,ih,hp,map_pow,map_add,map_mul,pow_succ]
    ring

end KSReturn