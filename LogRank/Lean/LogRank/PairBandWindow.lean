module

public import LogRank.PairBandCut

/-! Pick a dyadic spectral interval with nonnegligible mass, using just the rank on the chosen subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw BinaryGrowth
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype Z] {P Q M : Matrix Z Z ℝ} {z : Matrix X Z ℝ}

namespace Spectrum
variable (V : StatePick.View M) {d : Z → ℝ}

def belowCut (i : ℕ) := univ.filter fun j => V.d j ≤ tiny i

def window (i : ℕ) := belowCut V i \ belowCut V (i+1)

def lowMass (i : ℕ) := ∑ j ∈ belowCut V i, V.d j

theorem split (i : ℕ) : (∑ j ∈ window V i, V.d j) + lowMass V (i+1) = lowMass V i := by
  apply sum_sdiff
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans (tiny_rev (Nat.le_succ _))⟩

theorem start (ht : M.trace = 1) : lowMass V 0 = 1 := by
  have he : belowCut V 0 = univ := by
    ext j
    have hv := single_le_sum (s := univ) (f := V.d) (fun i _ => V.nn i) (mem_univ j)
    rw [V.sum_d,ht] at hv
    simp [belowCut,PairLaw.tiny,hv]
  rw [lowMass,he,V.sum_d,ht]

theorem stop (hr : M.rank ≤ 2^k) : lowMass V (k+1) ≤ 1/2 := by
  let T := (belowCut V (k+1)).filter fun j => V.d j ≠ 0
  have he : (∑ j ∈ T, V.d j) = lowMass V (k+1) := by
    apply sum_subset (filter_subset _ _)
    intro i hi hh
    exact Classical.byContradiction fun h => hh (mem_filter.mpr ⟨hi,h⟩)
  have hx : T.card ≤ 2^k := by
    refine le_trans (card_le_card (show T ⊆ univ.filter fun i => V.d i ≠ 0 from
      fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)) ?_
    rw [← Fintype.card_subtype]
    exact V.atoms.trans hr
  have hb : lowMass V (k+1) ≤ ∑ _ ∈ T, tiny (k+1) := by
    rw [← he]
    exact sum_le_sum fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2
  rw [sum_const,nsmul_eq_mul] at hb
  apply hb.trans
  rw [PairLaw.tiny,← div_eq_mul_inv,div_le_iff₀ (by positivity),pow_succ]
  have ha : (T.card:ℝ) ≤ 2^k := by exact_mod_cast hx
  linarith only [ha]

theorem middle (ht : M.trace = 1) (hr : M.rank ≤ 2^k) :
    ∃ i ≤ k, 1/(2*(k+1:ℝ)) ≤ ∑ j ∈ window V i, V.d j := by
  by_contra! hn
  have he : ∑ i ∈ Finset.range (k+1), (lowMass V i-lowMass V (i+1)) <
      ∑ _i ∈ Finset.range (k+1), 1/(2*(k+1:ℝ)) := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) ?_
    intro i hi
    linarith only [split V i,hn i (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [sum_range_sub',sum_const,card_range,nsmul_eq_mul,start V ht,Nat.cast_add,Nat.cast_one] at he
  have hh : ((k:ℝ)+1)*(1/(2*(k+1:ℝ))) = 1/2 := by field_simp
  linarith only [hh,he,stop V hr]

end Spectrum

end LogRank.PairBand
