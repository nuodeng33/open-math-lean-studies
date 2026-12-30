import KSFinalPlExact
import Mathlib.Data.Nat.Factorial.Basic

namespace KSFinal
namespace PoleGrowth

open KSFinal.OneDet KSFinal.RamifiedJet PowerSeries
variable {K : Type*} [Field K] [Algebra ℚ K]
variable {D : Derivation ℚ K K} {x : K⟦X⟧} {s g : ℕ}

def count : ℕ := 2 * Nat.factorial 21 / Nat.factorial 10

def activeSize : ℕ := 22 * 3^21 * count * Nat.factorial 21 * 4^10

def hiddenSize : ℕ := 22 * 3^21 * (124^21 * Nat.factorial 42 - count * Nat.factorial 21 * 4^10)

theorem count_value : count = 28158588057600 := by
  decide +kernel

theorem active_value : activeSize = 347155243432182293267836863765998474052501504000000 := by
  unfold activeSize
  rw [count_value]
  decide +kernel

theorem hidden_value : hiddenSize = 29614379238664926865854894978705339628835312893501571220517790722371107560304228215998282833640554496000000 := by
  unfold hiddenSize
  rw [count_value]
  decide +kernel

theorem gap_length : 2 * hiddenSize = 59228758477329853731709789957410679257670625787003142441035581444742215120608456431996565667281108992000000 := by
  rw [hidden_value]

theorem long_range (h : first_gap D x activeSize (2 * hiddenSize))
    (n : ℕ) (hn : n ≤ 59228758477329853731709789957410679257670625787003142441035581444742215120608456431996565667281108992000000) :
    least (all_zero D x n) (347155243432182293267836863765998474052501504000000 + n) := by
  rw [← active_value]
  exact growth h n (by rwa [gap_length])

theorem long_minimum (D : Derivation ℚ K K) {ι : ℕ → Type*}
    (inputs : ∀ n, ι n → K⟦X⟧)
    (n : ℕ) (hn : n ≤ 59228758477329853731709789957410679257670625787003142441035581444742215120608456431996565667281108992000000)
    (hi : Nonempty (ι n))
    (hc : ∀ i, first_gap D (inputs n i) activeSize (2 * hiddenSize)) :
    least (fun r => ∃ i, all_zero D (inputs n i) n r) (347155243432182293267836863765998474052501504000000 + n) := by
  rw [← active_value]
  exact reselect D inputs n (by rwa [gap_length]) hi hc

end PoleGrowth
end KSFinal
