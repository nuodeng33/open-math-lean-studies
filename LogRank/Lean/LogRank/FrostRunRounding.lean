module

public import LogRank.FrostRunRadix

/-! Rounding to a perfect power for the two matching scales. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FrostRun

theorem exponent_bound {p : ℕ} (hp : 1000000000000 ≤ p) :
    p*(16252000*p) ≤ (1843200*(p/1843200)) * (16252928*(1843200*(p/1843200))) := by
  have hh : 100000*p ≤ 100002*(1843200*(p/1843200)) := by omega
  have hw := Nat.mul_le_mul hh hh
  let n := 1843200*(p/1843200)
  change p*(16252000*p) ≤ n*(16252928*n)
  change 100000*p*(100000*p) ≤ 100002*n*(100002*n) at hw
  nlinarith only [hw,Nat.zero_le (n^2)]

end LogRank.FrostRun
