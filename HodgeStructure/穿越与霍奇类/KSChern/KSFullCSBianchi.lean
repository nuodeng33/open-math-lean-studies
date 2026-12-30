import KSFullCSPotential

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

variable {A B : Forms N}

theorem ddField (s : smooth A) (u v w : V) :
    dd u (field A v w) =
      dd u (dd v (A w)) - dd u (dd w (A v)) +
      (bracket (A v) (dd u (A w)) + bracket (dd u (A v)) (A w)) := by
  rw [field,exterior,bracket,
      ddAdd (f:=dd v (A w)-dd w (A v)) (g:=A v*A w-A w*A v) u ((ddSmooth v (s w)).sub (ddSmooth w (s v)))
        (((s v).mul (s w)).sub ((s w).mul (s v))),
      ddSub _ (ddSmooth v (s w)) (ddSmooth w (s v)),ddSub (f:=A v*A w) (g:=A w*A v) u ((s v).mul (s w)) ((s w).mul (s v)),
      ddMul _ (s v) (s w),ddMul _ (s w) (s v),bracket,bracket]
  abel

theorem bianchi (s : smooth A) (u v w : V) :
    cov A u (field A v w) + cov A v (field A w u) + cov A w (field A u v) = 0 := by
  simp only [cov,ddField s]
  rw [ddCommute (s w) u v,ddCommute (s v) u w,ddCommute (s u) v w]
  simp only [field,exterior,bracket]
  noncomm_ring

theorem ddPairCov (A : Forms N) {f g : Values N}
    (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) (u x : V) :
    dd u (fun y => pair (f y) (g y)) x =
      pair (cov A u f x) (g x) + pair (f x) (cov A u g x) := by
  have e := invariant (A u x) (f x) (g x)
  rw [ddPair a b]
  have m (F : Values N) : cov A u F x = dd u F x + bracket (A u x) (F x) := rfl
  rw [m,m,pairAdd,pairAdd']
  linear_combination -e

theorem covSkew (A : Forms N) (u v w : V) :
    cov A u (field A v w) = -cov A u (field A w v) := by
  rw [cov,cov,skewField A v w]
  have a : dd u (-field A w v) = -dd u (field A w v) := by
    funext x
    rw [dd,fderiv_neg]
    rfl
  rw [a,bracket,bracket,mul_neg,neg_mul]
  abel

end
end KSChern
