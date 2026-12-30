import KSFullCSPair

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

def half (A : Forms N) (x a b c d : V) : ℝ :=
  pair (field A a b x) (field A c d x) - pair (field A a c x) (field A b d x) +
  pair (field A a d x) (field A b c x)

def cross (A K : Forms N) (x a b c d : V) : ℝ :=
  pair (variation A K a b x) (field A c d x) + pair (variation A K c d x) (field A a b x)

def edge (K A : Forms N) (x a b c d : V) : ℝ :=
  dd a (triangle K A b c d) x - dd b (triangle K A a c d) x +
    dd c (triangle K A a b d) x - dd d (triangle K A a b c) x

variable {A K : Forms N}

set_option maxHeartbeats 700000 in
theorem derivation (k : smooth K) (s : smooth A) (x a b c d : V) :
    edge K A x a b c d =
      cross A K x a b c d - cross A K x a c b d + cross A K x a d b c := by
  simp only [edge,dTriangle k s,cross,variation,Pi.sub_apply,pairSub]
  linear_combination -(bianchiPair s x b c d (K a x)) + bianchiPair s x a c d (K b x) -
    bianchiPair s x a b d (K c x) + bianchiPair s x a b c (K d x)

omit [DecidableEq N] in
theorem simpson (X Y Z T W U : End N) :
    let R := (1/2:ℝ) • (X+Y) - (1/4:ℝ) • Z
    let S := (1/2:ℝ) • (T+W) - (1/4:ℝ) • U
    (pair (X-Y+Z) T + pair (T-W+U) X +
      4 * (pair (X-Y) S + pair (T-W) R) +
      (pair (X-Y-Z) W + pair (T-W-U) Y)) / 6 =
       pair X T - pair Y W := by
  simp only [pairAdd,pairAdd',pairSub,pairSub',pairScale']
  rw [pairSwap T X,pairSwap W X,pairSwap U X,pairSwap T Y,pairSwap W Y,
      pairSwap U Y,pairSwap T Z,pairSwap W Z]
  ring

end
end KSChern
