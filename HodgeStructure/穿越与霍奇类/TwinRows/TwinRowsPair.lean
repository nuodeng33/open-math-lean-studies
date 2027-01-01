import TwinRowsPartner

namespace TwinRows

open Finset Function Filter Topology
open scoped Classical

variable {P I J H : Type*} [AddCommGroup H] [Module ℝ H]
  (f : P → H →ₗ[ℝ] ℝ) (a : P → ℝ)

variable [Fintype P]

theorem collide (ha : valid f a) (h : flat f a)
    (hzero : ∀ v, ∑ i, f i v = 0) {p : P} (hp : f p ≠ 0) :
    ∃ i, i ≠ p ∧ ∃ r : ℝ, r ≠ 0 ∧ f i = r • f p := by
  by_contra! hn
  have he : alone f p := by
    rintro i hi ⟨r,hr,he⟩
    exact hn i hi r hr he
  obtain ⟨v,hv⟩ := normalized (f p) hp
  obtain ⟨t,_,_,y,h1,h2,heq⟩ := unblocked f a ha hp he v hv
  have hs := Finset.sum_congr (s₁ := univ) rfl (fun i _ => heq i)
  rw [sum_sub_distrib,h _ _ h1 h2,sub_self,sum_sub_distrib,← Finset.mul_sum,hzero] at hs
  simp at hs

theorem net_zero [Fintype J] (blk : P → J) (hc : cancels blk f) (v : H) :
    ∑ i, f i v = 0 := by
  have hz : ∑ i, f i = 0 := by
    rw [← Finset.sum_fiberwise (s := univ) blk]
    exact Finset.sum_eq_zero fun j _ => hc j
  simpa only [LinearMap.sum_apply,LinearMap.zero_apply] using
    congrArg (fun g : H →ₗ[ℝ] ℝ => g v) hz

end TwinRows
