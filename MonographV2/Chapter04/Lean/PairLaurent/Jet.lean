module

public import MeanPair.Binomial

/-! PAIR-CHARTS. Logarithmic drops of real power series after the leading monomial has been removed. -/
@[expose] public section
namespace MultiplicationBudget.PairLaurent
open Filter Topology Set Polynomial
noncomputable section

open MeanPair

variable {u v : PS} {m n : ℕ} {G D P : ℝ[X]}

abbrev atRow (n : ℕ) (u : PS) := PowerSeries.coeff n u

def logFive (u : PS) := atRow 5 u - atRow 2 u * atRow 3 u

structure Center (u : PS) : Prop where
  lead : PowerSeries.constantCoeff u = 1
  next : atRow 1 u = 0

lemma constant (h : PowerSeries.constantCoeff u = 1) : atRow 0 u = 1 := by
  rw [atRow,PowerSeries.coeff_zero_eq_constantCoeff_apply,h]

lemma convolution (n : ℕ) (u v : PS) :
    atRow n (u*v) = ∑ i ∈ Finset.range (n+1), atRow i u * atRow (n-i) v := by
  rw [atRow,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma next_row (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1) :
    atRow 1 (u*v) = atRow 1 u + atRow 1 v := by
  rw [convolution]
  norm_num [Finset.sum_range_succ,constant hu,constant hv]
  ring

lemma Center.mul (hu : Center u) (hv : Center v) : Center (u*v) := by
  constructor
  · rw [map_mul,hu.lead,hv.lead,mul_one]
  rw [next_row hu.lead hv.lead,hu.next,hv.next,add_zero]

lemma Center.drops (hu : Center u) (hv : Center v) :
    atRow 2 (u*v) = atRow 2 u + atRow 2 v ∧
    atRow 3 (u*v) = atRow 3 u + atRow 3 v ∧
    logFive (u*v) = logFive u + logFive v := by
  have hu₀ := constant hu.lead
  have hv₀ := constant hv.lead
  have h₂ : atRow 2 (u*v) = atRow 2 u + atRow 2 v := by
    rw [convolution]
    norm_num [Finset.sum_range_succ,hu₀,hv₀,hu.next,hv.next]
    ring
  have h₃ : atRow 3 (u*v) = atRow 3 u + atRow 3 v := by
    rw [convolution]
    norm_num [Finset.sum_range_succ,hu₀,hv₀,hu.next,hv.next]
    ring
  refine ⟨h₂,h₃,?_⟩
  simp only [logFive,h₂,h₃]
  rw [convolution]
  norm_num [Finset.sum_range_succ,hu₀,hv₀,hu.next,hv.next]
  ring

lemma Center.quotient (hu : Center u) (hv : Center v) :
    atRow 5 (u*v⁻¹) = logFive u - logFive v +
      (atRow 2 u-atRow 2 v)*(atRow 3 u-atRow 3 v) := by
  let w := u*v⁻¹
  have he : v*w = u := by
    unfold w
    rw [mul_left_comm,PowerSeries.mul_inv_cancel _ (by rw [hv.lead];exact one_ne_zero),mul_one]
  have hw₀ : PowerSeries.constantCoeff w = 1 := by
    rw [show w = u*v⁻¹ from rfl,map_mul,PowerSeries.constantCoeff_inv,hu.lead,hv.lead,inv_one,mul_one]
  have hw : Center w := by
    have h := next_row hv.lead hw₀
    rw [he,hu.next,hv.next,zero_add] at h
    exact ⟨hw₀,h.symm⟩
  obtain ⟨ha,hb,hc⟩ := hv.drops hw
  rw [he] at ha hb hc
  change atRow 5 w = _
  rw [ha,hb,hc]
  unfold logFive
  ring

end
end MultiplicationBudget.PairLaurent
