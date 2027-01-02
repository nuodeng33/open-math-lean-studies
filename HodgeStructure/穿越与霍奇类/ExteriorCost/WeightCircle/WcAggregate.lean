import WcProduct

noncomputable section
namespace WeightCircle

variable {ι : Type} [Fintype ι] (X : ι → Row)

theorem below : (highJet X).trace4 ≤ (lowJet X).trace4 := by
  rw [highJet,lowJet,Jet.batch4,Jet.batch4]
  exact Finset.sum_le_sum fun i _ => (X i).cumulant

theorem above (h : 0 < length X) :
    length X + (∑ i, (X i).cost) <
       (highJet X).trace2 - (lowJet X).trace2 := by
  have d := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (X i).drift)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,div_eq_mul_inv,← Finset.sum_mul] at d
  rw [highJet,lowJet,Jet.batch2,Jet.batch2,length]
  linarith only [d,epsPos X h]

theorem bill (h : 0 < length X) :
    length X * width X + 4 * length X^2 <
      ((highJet X).trace2 - (lowJet X).trace2)*width X := by
  have d := mul_lt_mul_of_pos_right (above X h) (wide X h)
  linarith only [d,combine X]

end WeightCircle
