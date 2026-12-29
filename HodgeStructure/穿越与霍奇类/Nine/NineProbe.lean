import NineLift

namespace NineTable

/-- To read the Y₁ volume, only terms of total row count 3 contribute.
The factor 4^4 from the exponential is applied at the end. -/
def probe (i j : V) : ℤ :=
  ((sectionRows leftMap i).flatMap fun l =>
    (sectionRows rightMap j).map fun r =>
       (-8:ℤ)^3 * (minor (⟨0,1,0,0⟩ :: (l.r ++ r.r)))^4).sum

def aggregate (f : V → V → ℤ) : ℤ :=
  ((List.finRange 8).map fun i => ((List.finRange 8).map fun j => f i j).sum).sum

set_option maxRecDepth 4000
set_option maxHeartbeats 3200000

theorem massTotal : aggregate mass = 30408704 := by decide +kernel
theorem probeTotal : aggregate probe = -540672 := by decide +kernel

theorem unitMass : aggregate mass = 4 * 2^8 * 29696 := by rw [massTotal]; norm_num
theorem unitProbe : aggregate probe * 4^4 = 4 * 2^10 * (-33792) := by rw [probeTotal]; norm_num

theorem unscaledRank : aggregate mass * 16^2 = 7784628224 := by rw [massTotal]; norm_num

/-- A column of a signed permutation on 32 coordinates. -/
abbrev Signed := Fin 32 → Fin 32 × ℤ

def applyAfter (g h : Signed) : Signed :=
  fun i => ((g (h i).1).1,(g (h i).1).2 * (h i).2)

def diag (a : ℤ) : Signed := fun i => (i,a)

end NineTable
