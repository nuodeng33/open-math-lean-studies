import TwinRowsKernel

namespace TwinRows

open Finset Function Filter Topology
open scoped Classical

variable {P I J H : Type*} [AddCommGroup H] [Module ℝ H]
  (f : P → H →ₗ[ℝ] ℝ) (a : P → ℝ)

def alone (p : P) : Prop :=
  ∀ i, i ≠ p → ¬ ∃ r : ℝ, r ≠ 0 ∧ f i = r • f p

theorem next_safe (ha : valid f a) {p : P} (hp : f p ≠ 0) (hn : alone f p)
    (i : P) (hi : i ≠ p) (S : Finset P) {z : H}
    (hz : read f a z p = 0) (hg : ∀ j ∈ S, Int.fract (read f a z j) ≠ 0) :
    ∃ y, read f a y p = 0 ∧ ∀ j ∈ insert i S, Int.fract (read f a y j) ≠ 0 := by
  by_cases hb : Int.fract (read f a z i) ≠ 0
  · exact ⟨z,hz,(forall_mem_insert _ _ _).mpr ⟨hb,hg⟩⟩
  have hx : f i ≠ 0 := by
    intro h
    exact hb (by simpa [read,h] using ha i h)
  obtain ⟨v,hv,he⟩ := transverse (f p) (f i) hp hx (hn i hi)
  obtain ⟨t,ht,ht',hm⟩ := small_time (stable_others f a S hg v)
  refine ⟨z+t • v,by rw [along,hz,hv,mul_zero,add_zero],
     (forall_mem_insert _ _ _).mpr ⟨?_,hm⟩⟩
  obtain ⟨k,hk⟩ := Int.fract_eq_zero_iff.mp (not_ne_iff.mp hb)
  rw [along,← hk,he,mul_one,Int.fract_intCast_add]
  exact (cross_pos ht ht').2

end TwinRows
