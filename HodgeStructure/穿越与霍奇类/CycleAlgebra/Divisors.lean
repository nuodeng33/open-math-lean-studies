import Std

/-!
Two elementary transforms. Only the integer constraints at the two generic
divisors and the degree-two coefficient recursion are used here.
-/
namespace Cycle.Divisors

theorem incompatible {h t x y : Int} {b c l m : Nat}
    (pos : 0 < h)
    (t0 : t ≤ 0)
    (loss : x = 0 ∨ x = 1)
    (gain : y = 0 ∨ y = 1)
    (fixed : t = 0 → x = 1 ∧ y = 0)
    (neg : -h ≤ t → x = 0 → l ≤ b)
    (dual : -h ≤ t → y = 1 → m ≤ c)
    (large : b+c < l+m) :
    t + (y-x)*h < 0 := by
  rcases loss with hx | hx <;> rcases gain with hy | hy <;> subst x <;> subst y
  all_goals
    simp
    omega

universe u
variable {C : Type u}

structure EvenFactor (z : C) (source target : Nat → C) where
  step : Nat → C → C → C → C
  keep : ∀ i c, step i c z z = c
  first : target 1 = source 1
  eq : ∀ i, target (i+2) = step i (source (i+2)) (target i) (source i)

theorem odd_preserved {z : C} {a e : Nat → C}
    (fac : EvenFactor z a e) (n : Nat)
    (van : ∀ i < n, a (2*i+1) = z) : e (2*n+1) = a (2*n+1) := by
  induction n with
  | zero => exact fac.first
  | succ n ih =>
    have h : e (2*n+1) = a (2*n+1) := ih (fun i hi => van i (by omega))
    have hz := van n (by omega)
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, fac.eq, h, hz, fac.keep]

def delta (x : Rat) (j : Nat) : Rat :=
  -x^j + (x-1)^j + (1-x)^j - (-x)^j

theorem odd_moment (x : Rat) (n : Nat) : delta x (2*n+1) = 0 := by
  have odd (u : Rat) : (-u)^(2*n+1) = -(u^(2*n+1)) := by
    induction n with
    | zero =>
      simp
    | succ i ih =>
      rw [show 2*(i+1)+1 = (2*i+1)+2 by omega, Rat.pow_succ _ (2*i+1+1),
          Rat.pow_succ _ (2*i+1), Rat.pow_succ u (2*i+1+1),
          Rat.pow_succ u (2*i+1), ih]
      grind
  unfold delta
  rw [odd,show (1:Rat)-x = -(x-1) by grind, odd]
  grind

theorem c2 (x : Rat) : delta x 2 = -2 * (2*x-1) := by
  unfold delta
  grind

theorem ratio (x y : Rat) :
    (1+x*y)*(1-x*y)*(1-(x-1)^2*y^2) =
      (1-x^2*y^2)*(1+(x-1)*y)*(1-(x-1)*y) := by grind

#print axioms incompatible
#print axioms odd_preserved
#print axioms odd_moment
#print axioms c2
#print axioms ratio
end Cycle.Divisors
