import FixedGapPower

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Spectrum (G : Matrix ι ι K) (l r : K) where
  X : Matrix ι ι K
  Y : Matrix ι ι K
  forw : Xᵀ * G = G * Y
  rev : Yᵀ * G = G * X
  total : X+Y = (2*r-l) • (1 : Matrix ι ι K)
  prod : X*Y = r^2 • (1 : Matrix ι ι K)
  back : Y*X = r^2 • (1 : Matrix ι ι K)

theorem factor {G : Matrix ι ι K} {l r : K} (hg : Gᵀ = G) (dg : 0 < G.det)
    (hr : 0 < l*(4*r-l)) (B : Spectrum G l r) (bad : ¬ 4 ∣ Fintype.card ι) :
    IsSquare (G.det * (l*(4*r-l))) :=
  odd_test hg (polarized B.forw B.rev) dg (power B.total B.prod B.back) hr bad

end FixedGap
