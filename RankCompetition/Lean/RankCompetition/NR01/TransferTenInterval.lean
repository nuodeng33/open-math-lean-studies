module

public import RankCompetition.NR01.TransferTenFastAudit

/-! Join certificates for contiguous half-open intervals. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast

def Interval (a b : ℕ) := ∀ p, a ≤ p → p < b → Certified p

theorem Interval.one {a : ℕ} (h : Certified a) : Interval a (a+1) := by
  intro p hp hp'
  have e : p = a := by omega
  rw [e]
  exact h

theorem Interval.join {a b c : ℕ} (h : Interval a b) (g : Interval b c) :
    Interval a c := by
  intro p hp hp'
  by_cases hl : p < b
  · exact h p hp hl
  exact g p (by omega) hp'

end RankCompetition.NR01.Odd.Ten.Fast
