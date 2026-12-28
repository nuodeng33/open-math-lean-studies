module

public import StableProfiles.Rim
public import StableProfiles.Price

@[expose] public section
namespace MultiplicationBudget.StableProfiles
open ReverseBounds LocalFlags Finset MeasureTheory
noncomputable section

namespace Row

variable (p q r : Row)

lemma paired_overlap (le : q.z ≤ p.a) (later : p.z < r.z) (sum : r.z = p.a+q.z) :
    p.E q + p.E r ≤ 1 := by
  have gap := level_le (show 0 < 2*q.z from Nat.mul_pos (by decide) q.pos)
    (show 2*q.z ≤ r.z by omega)
  rw [level_mul (by decide) q.pos,level_two,add_comm] at gap
  exact paired p.range q.density r.density (p.left q le) (level_lt p.pos later) gap

/-- The arithmetic mean of the two factors controls the low
partner's overlap in terms of the log separation alone. -/
lemma low_partner (le : q.z ≤ p.a) (later : p.z < r.z) (sum : r.z = p.a+q.z) :
    p.E q ≤ r.y-p.y := by
  have near : p.z ≤ 2*p.a := by omega
  have cap := start_bound q.pos (q.pos.trans_le le) sum.ge
  have zero : p.y < r.y := level_lt p.pos later
  have aux := q.density.upper_pair p.range (p.left q le)
  change 2*p.E q ≤ _ at aux
  have step : q.y ≤ 2*r.y-level p.a-2 := by
    unfold y
    unfold width at cap
    linarith only [cap]
  have middle : p.x = p.y-level p.a := by rw [x,spread,ite_eq_left near];rfl
  have bd : max (q.y-(p.y+p.x-2)) 0 ≤ 2*(r.y-p.y) :=
    max_le (by linarith only [step,middle]) (by linarith only [zero])
  linarith only [aux,bd]

lemma E_rim : p.E q + p.G q ≤ 1 := by
  linarith only [p.strong q,p.G_le q,p.range.2,q.height,q.gap_le]

theorem rim_price : Price p (fun j => p.E j + p.G j) := by
  constructor
  · exact p.E_rim
  · intro j le
    rw [p.G_low j le,add_zero]
    exact p.earlier j le
  · intro j le small
    rw [p.G_low j le,p.early j le small,add_zero]
  intro j k le late eq
  rw [p.G_low j le,add_zero]
  rcases (p.G_nonneg k).eq_or_lt with zero|pos
  · rw [←zero,add_zero]
    exact p.paired_overlap j k le late eq
  linarith only [p.low_partner j k le late eq,p.G_close k pos,p.G_le k,
    p.strong k,p.range.2,k.gap_le,k.height]

end Row

end
end MultiplicationBudget.StableProfiles
