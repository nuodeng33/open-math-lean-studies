module

public import StableProfiles.Locality
public import StableProfiles.Price

@[expose] public section
namespace MultiplicationBudget.StableProfiles
open ReverseBounds LocalFlags Finset MeasureTheory
noncomputable section

namespace Row

def fee (p q : Row) := p.E q + p.excess q/2 - p.toll q

variable (p q : Row)

lemma narrow_fee (hx : p.x < 1/2) : p.fee q ≤ 1/2 := by
  by_cases far : ¬p.close q
  · exact (p.charge_zero q (p.E_far q far)).trans (by norm_num)
  have h : p.h = p.x := min_eq_left (by linarith only [hx])
  rw [fee,p.toll_of_close q (not_not.mp far),h,excess,ite_eq_right hx.not_ge]
  have dev := q.dev_mid p
  rw [q.flip] at dev
  linarith only [dev]

lemma wide_fee (hx : 1/2 ≤ p.x) : p.fee q ≤ 1-p.h := by
  by_cases far : ¬p.close q
  · exact (p.charge_zero q (p.E_far q far)).trans (sub_nonneg.mpr p.height_le)
  rw [fee,p.toll_of_close q (not_not.mp far),excess,ite_eq_left hx]
  linarith only [min_le_right (p.E q) (1-p.E q)]

lemma wide_low (hx : 1/2 ≤ p.x) (le : q.z ≤ p.a) : p.fee q ≤ p.h := by
  by_cases far : ¬p.close q
  · exact (p.charge_zero q (p.E_far q far)).trans p.height
  have h : p.h = 1-p.x := min_eq_right (by linarith only [hx])
  rw [fee,p.toll_of_close q (not_not.mp far),excess,ite_eq_left hx,h]
  linarith only [min_le_left (p.E q) (1-p.E q),p.low q le]

/-- For a narrow later row each price is at most one half.
For a wide later row a low partner costs at most h, its mate at
most 1-h. Both estimates work at the change of regime. -/
theorem deviation_price : Price p p.fee := by
  constructor
  · intro j
    rcases lt_or_ge p.x (1/2) with narrow|wide
    · exact (p.narrow_fee j narrow).trans (by norm_num)
    exact (p.wide_fee j wide).trans (sub_le_self _ p.height)
  · intro j le
    rcases lt_or_ge p.x (1/2) with narrow|wide
    · exact p.narrow_fee j narrow
    exact (p.wide_low j wide le).trans (by linarith only [p.gap_le,wide])
  · intro j le small
    exact p.charge_zero j (p.early j le small)
  intro j k le _ _
  rcases lt_or_ge p.x (1/2) with narrow|wide
  · linarith only [p.narrow_fee j narrow,p.narrow_fee k narrow]
  linarith only [p.wide_low j wide le,p.wide_fee k wide]

end Row

end
end MultiplicationBudget.StableProfiles
