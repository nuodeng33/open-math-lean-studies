module

public import LogRank.BlockPattern
public import LogRank.BlockSpec

/-! Subsets at or above the threshold enter the Walsh sum. This four-letter
variant follows the diagonal strategy of Pabbaraju (arXiv:2608.02533v2, §4 and
Corollary 4.2) with a different kernel and subset distribution. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


def freq (z : Square n) : ℝ :=
  spectral (fun i j => base (z i j)) (fun i j => tilt (z i j))

theorem freq_top (hn : n = 64*m) (hm : 16 ≤ m) :
    1 ≤ freq (origin n) := by
  simpa only [freq,origin,base,tilt,ite_true] using spectral_top hn hm

theorem freq_lower (hn : n = 64*m) (hm : 16 ≤ m) (z : Square n) :
    -1 ≤ 2^(m*m) * freq z :=
  spectral_lower hn hm _ _ fun i j => base_cases (z i j)

def eligible (n : ℕ) : Finset (Finset (Fin n)) := univ.filter (fun S => n ≤ 64*S.card)

theorem freq_split (z : Square n) :
    freq z = ∑ i, ∑ S ∈ eligible n, slice i S z := by
  simp only [freq,spectral,eligible,slice,mul_sum]

theorem freq_support {f : Square n → Square n → Bool} (hf : Rich f)
    {x y : Square n} (h : f x y = false) :
    ∑ z, freq z * (phi z x * phi z y) = 0 := by
  simp only [freq_split,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun S hS => ?_
  by_contra hd
  have hg := hf i S (mem_filter.mp hS).2 _ _ (slice_supported hd)
  simp [h] at hg

end LogRank.BlockLift
