import TwinRowsTilt

namespace TwinRows

open Finset Function Filter Topology
open scoped Classical

variable {P I J H : Type*} [AddCommGroup H] [Module ℝ H]
  (f : P → H →ₗ[ℝ] ℝ) (a : P → ℝ)

theorem avoid (ha : valid f a) {p : P} (hp : f p ≠ 0) (hn : alone f p)
    (S : Finset P) (hs : p ∉ S) :
    ∃ y, read f a y p = 0 ∧ ∀ j ∈ S, Int.fract (read f a y j) ≠ 0 := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨v,hv⟩ := normalized (f p) hp
    exact ⟨(-a p) • v,by simp [read,hv],by simp⟩
  | @insert i S _ ih =>
    obtain ⟨y,hy,hm⟩ := ih fun h => hs (mem_insert_of_mem h)
    exact next_safe f a ha hp hn i (by intro h; subst i; simp at hs) S hy hm

end TwinRows
