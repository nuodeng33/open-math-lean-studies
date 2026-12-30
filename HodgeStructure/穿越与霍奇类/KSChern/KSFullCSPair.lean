import KSFullCSBianchi

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

def triangle (K A : Forms N) (a b c : V) : V → ℝ :=
  fun x => pair (K a x) (field A b c x) - pair (K b x) (field A a c x) +
       pair (K c x) (field A a b x)

variable {A K : Forms N}

theorem smooth.triangleEval (k : smooth K) (s : smooth A) (a b c : V) :
    ContDiff ℝ ∞ (triangle K A a b c) :=
  ((smoothPair (k a) (s.curve b c)).sub (smoothPair (k b) (s.curve a c))).add
    (smoothPair (k c) (s.curve a b))

theorem dTriangle (k : smooth K) (s : smooth A) (x u a b c : V) :
    dd u (triangle K A a b c) x =
      (pair (cov A u (K a) x) (field A b c x) + pair (K a x) (cov A u (field A b c) x)) -
      (pair (cov A u (K b) x) (field A a c x) + pair (K b x) (cov A u (field A a c) x)) +
      (pair (cov A u (K c) x) (field A a b x) + pair (K c x) (cov A u (field A a b) x)) := by
  let p := fun v w r y => pair (K v y) (field A w r y)
  have h (v w r) : ContDiff ℝ ∞ (p v w r) := smoothPair (k v) (s.curve w r)
  change dd u (p a b c - p b a c + p c a b) x = _
  rw [ddAdd (f:=p a b c-p b a c) u ((h _ _ _).sub (h _ _ _)) (h _ _ _),ddSub u (h _ _ _) (h _ _ _),
     Pi.add_apply,Pi.sub_apply]
  exact congrArg₂ (·+·) (congrArg₂ (·-·)
    (ddPairCov A (k a) (s.curve b c) u x) (ddPairCov A (k b) (s.curve a c) u x))
    (ddPairCov A (k c) (s.curve a b) u x)

theorem bianchiPair (s : smooth A) (x a b c : V) (M : End N) :
    pair M (cov A a (field A b c) x) - pair M (cov A b (field A a c) x) +
      pair M (cov A c (field A a b) x) = 0 := by
  have t := congrFun (bianchi s a b c) x
  rw [covSkew A b c a,Pi.add_apply,Pi.add_apply,Pi.neg_apply,Pi.zero_apply,
     ←sub_eq_add_neg] at t
  rw [←pairSub',←pairAdd',t,pair,mul_zero,map_zero]

end
end KSChern
