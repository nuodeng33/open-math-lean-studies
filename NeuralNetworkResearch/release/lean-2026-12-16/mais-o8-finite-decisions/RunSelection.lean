import FastSelection

/-! Runtime smoke test. L=4, m=1, η=1, σ=1/2. A coarse, strictly
sub-unit tolerance exercises the least-stage loop through its two-cell pilot.
This is not a practical high-precision algorithm. -/
namespace MAIS.CoinLine.Cert.Smoke
open Box
open scoped NNReal

def stepName (_ : ℕ) : Box := const 1
def scaleName (_ : ℕ) : Box := const (1/2)
def eps : ℚ := 999999/1000000

theorem done : ∃ n, narrow eps (fast 1 4 stepName scaleName n) = true := by
  let v : ℝ≥0 := ⟨(1/2:ℝ)^2, by positivity⟩
  have hp : 0 < (v:ℝ) := by change 0 < (1/2:ℝ)^2; norm_num
  have hH : Names stepName 1 :=
    ⟨fun _ => by simpa [stepName] using holds_const 1,
     by simpa [stepName] using narrows_const 1⟩
  have hU : Names scaleName (Real.sqrt v) := by
    change Names scaleName (Real.sqrt ((1/2:ℝ)^2))
    rw [Real.sqrt_sq (by norm_num)]
    exact ⟨fun _ => by simpa [scaleName] using holds_const (1/2),
      by unfold scaleName; simpa using narrows_const (1/2)⟩
  exact fast_found (by norm_num) hp hH hU _ _ (by norm_num [eps])

def answer : ℚ × ℚ :=
  let a := computeFast 1 4 stepName scaleName eps done
  (a.l,a.r)

#print axioms done
#eval Nat.find done
#eval answer

def oneBox (k : ℤ) : Bool × Bool × ℚ :=
  let p := uniformKey 1 k
  let B := enclosure 4 p
  (certify 4 true 4 (stepName 4) 4 B,
   certify 4 false 4 (stepName 4) 4 B,
   lower 4 (const (1/4)) p)

#eval oneBox 5
#eval oneBox (-6)
#eval oneBox 15
#eval oneBox (-16)
#eval oneBox 0

end MAIS.CoinLine.Cert.Smoke
