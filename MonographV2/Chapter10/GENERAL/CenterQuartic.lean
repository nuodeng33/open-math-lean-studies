import ActualCanonicalFlags
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

/-- The center depends only on the original first two gates, not on a later
row or the final readout; this is the polynomial coordinate needed in each
higher gate-specific exclusion chart. -/
theorem actualCenter_quartic {m:ℕ} (z:NormalizedSource m) (hm:2≤m) :
    actualCenter z=(wire X (weights (slots m z.val)) 2 3).coeff 3/4 := by
  have hzero := actualCentered_penultimate_zero z (j:=2) le_rfl hm
  rw [actualCanonical_penultimate z _ (j:=2) le_rfl] at hzero
  have hd : (wire X (weights (slots m z.val)) 2 3).natDegree=4 := by
    have h := (rawRegister_degree_monic z 0 2).1
    simpa [rawRegister,hm] using h
  have hc : (wire X (weights (slots m z.val)) 2 3).coeff 4=1 := normalized_topWire z 2 hm
  change (rawRegister z (actualCenter z) 2).coeff 3=0 at hzero
  rw [rawRegister,ite_eq_left hm,translated_penultimate _ 3 hd,hc] at hzero
  norm_num at hzero
  linarith

end
end MF01.General
