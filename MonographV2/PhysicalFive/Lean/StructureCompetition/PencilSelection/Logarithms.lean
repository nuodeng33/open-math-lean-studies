module

public import StructureCompetition.PencilSelection.SixteenDirect

/-!
# Logarithmic drops two, three and five in centered coordinates

PAIR-OBSTRUCTION.md §2. A centered correction four rows down
is invisible in all three drops. The quartic identity follows
from the absent fifth coefficient of its reversed polynomial.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

abbrev Drops := ℝ × ℝ × ℝ

def logRows (P : HeadSeries) : Drops :=
  (PowerSeries.coeff 2 P, PowerSeries.coeff 3 P,
    PowerSeries.coeff 5 P-PowerSeries.coeff 2 P*PowerSeries.coeff 3 P)

def logDrops (d : ℕ) (p : ℝ[X]) : Drops := logRows (headSeries d p)

def quarticCheck (v : Drops) : ℝ := v.2.2+v.1*v.2.1
def chi (f g : ℝ[X]) : ℝ := quarticCheck (logDrops 20 g - (2/3:ℝ) • logDrops 24 f)

theorem log_product {p q : HeadSeries}
    (hp : PowerSeries.coeff 0 p = 1) (hq : PowerSeries.coeff 0 q = 1)
    (ep : PowerSeries.coeff 1 p = 0) (eq : PowerSeries.coeff 1 q = 0) :
    logRows (p*q) = logRows p + logRows q := by
  ext <;> norm_num [logRows,series_product,Finset.sum_range_succ,hp,hq,ep,eq] <;> ring

variable {p q : ℝ[X]} {i j n k : ℕ}

theorem MonicBlock.leading (h : MonicBlock k p) :
    PowerSeries.coeff 0 (headSeries (4*k) p) = 1 := by
  rw [head_coeff,revAt_zero,h.2]

theorem MonicBlock.centered (h : MonicBlock k p) (hk : 0 < k) :
    PowerSeries.coeff 1 (headSeries (4*k) p) = 0 := by
  rw [head_coeff,revAt_le (by omega : 1 ≤ 4*k)]
  exact h.next

theorem logDrops_mul (hi : 0 < i) (hj : 0 < j) (hp : MonicBlock i p) (hq : MonicBlock j q) :
    logDrops (4*i+4*j) (p*q) = logDrops (4*i) p + logDrops (4*j) q := by
  rw [logDrops,head_mul hp.degree.le hq.degree.le]
  exact log_product hp.leading hq.leading (hp.centered hi) (hq.centered hj)

theorem logDrops_eq (hk : 0 < k) (h : p-q ∈ alignedRows k 0) :
    logDrops (4*k+4) p = logDrops (4*k+4) q := by
  have he (j : ℕ) (hj : j = 2 ∨ j = 3 ∨ j = 5) :
      PowerSeries.coeff j (headSeries (4*k+4) p) =
        PowerSeries.coeff j (headSeries (4*k+4) q) := by
    rw [head_coeff,head_coeff,revAt_le (by omega : j ≤ 4*k+4)]
    apply sub_eq_zero.mp
    rw [← coeff_sub]
    obtain ⟨hd,hz⟩ := aligned_iff.mp h
    rcases hj with rfl|rfl|rfl
    · exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
    · exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
    rw [show 4*k+4-5 = 4*k-1 by omega,hz,mul_zero,zero_mul]
  simp only [logDrops,logRows,he 2 (by decide),he 3 (by decide),he 5 (by decide)]

theorem logDrops_quartic (h : MonicBlock 1 p) : quarticCheck (logDrops 4 p) = 0 := by
  simp only [logDrops,logRows,quarticCheck,sub_add_cancel,head_coeff,
    revAt_eq_self_of_lt (by decide : 4 < 5)]
  exact coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by decide))

end
end StructureCompetition.PencilSelection
