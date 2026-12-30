import BezoutPair

namespace IntegerAssembly
open Finset
noncomputable section
variable {I : Type*} [Fintype I]

def small (w : I → ℤ) (i j : I) (p : I → ℤ) :=
  total w p = 0 ∧ (∀ k, k ≠ i → k ≠ j → p k = 0) ∧
    (∑ k, |p k|) ≤ w i + w j

theorem allPairs {w : I → ℤ} [Nonempty I] (hw : ∀ i, 0 < w i) :
    ∃ P : I → I → I → ℤ, (∀ i j, small w i j (P i j)) ∧
      ∀ t, total w t = 0 → ∃ a : I → I → ℤ,
        ∀ k, (∑ i, ∑ j, a i j * P i j k) = t k := by
  classical
  obtain ⟨m,c,v,hm,hv,he,hc⟩ := commonFactor hw
  have hle (i : I) : v i ≤ w i := by
    rw [he]
    exact le_mul_of_one_le_left (hv i).le (show 1 ≤ m from hm)
  refine ⟨edge v, fun i j => ⟨weighsZero he i j, localEdge v i j,
      (edgeCost hv i j).trans (add_le_add (hle i) (hle j))⟩,?_⟩
  intro t ht
  have h0 : total v t = 0 := by
    have h : total w t = m * total v t := by
      unfold total
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [he,mul_assoc]
    rw [h] at ht
    exact (mul_eq_zero.mp ht).resolve_left hm.ne'
  refine ⟨fun i j => t i*c j,?_⟩
  intro k
  simpa only [hc,h0,mul_one,zero_mul,sub_zero] using expand v t c k

end
end IntegerAssembly
