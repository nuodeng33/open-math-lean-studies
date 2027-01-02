import WcAggregate
import WcMass

noncomputable section
namespace WeightCircle

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (X : ι → Row) (p v : κ → ℝ)

def law : Jet := ⟨moment p v 2 / 2, moment p v 4 / 24⟩

structure Match : Prop where
  mass : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  abs : ∀ i, 0 ≤ v i
  compare : highJet X = (law p v).mul (lowJet X)

theorem chart2 (t : Match X p v) :
    (highJet X).trace2 - (lowJet X).trace2 = moment p v 2 := by
  rw [t.compare,Jet.add2,add_sub_cancel_right,law,Jet.trace2]
  dsimp
  ring

theorem chart4 (t : Match X p v) :
    moment p v 4 ≤ 3 * moment p v 2 ^ 2 := by
  have n := below X
  rw [t.compare,Jet.add4] at n
  have a := (add_le_iff_nonpos_left).mp n
  unfold law Jet.trace4 at a
  dsimp at a
  linarith only [a]

def mean := moment p v 1 / 2

end WeightCircle
