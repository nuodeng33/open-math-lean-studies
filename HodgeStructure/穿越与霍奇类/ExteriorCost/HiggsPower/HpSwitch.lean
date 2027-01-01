import HpReady

namespace HiggsPower
variable {K : Type*} [Field K]

theorem marked (P Q X Y : K) (e : Y^2 = X^3 + Q*X + P^2)
    (hp : P ≠ 0) (hq : Q ≠ 0) :
    (Y/P)^2 = energy (P^4/Q^3) (Q*X/P^2) := by
  unfold energy
  field_simp
  linear_combination e

theorem markless (P R X Y : K) (e : Y^2 = X^3 + R^2*X + P^2)
    (hp : P ≠ 0) :
    let b := R^6/P^4
    let z := R^2*X/P^2
    (R^3*Y/P^3)^2 = z^3 + b*(z+1) := by
  dsimp only
  field_simp
  linear_combination R^6*e

theorem twist (b s X Y : K) (e : Y^2 = X^3 + b*(X+1))
    (h : s^2=b) (hs : s≠0) :
    (Y/s)^2 = energy (1/b) X := by
  subst b
  unfold energy
  field_simp
  linear_combination e

end HiggsPower
