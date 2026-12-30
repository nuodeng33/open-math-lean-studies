import KSFinalAnMove
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Connected.Clopen

namespace KSFinal
namespace Anchor

open Finset
open scoped TensorProduct

variable {R S : Type*} [NormedRing R] [TopologicalSpace S]

theorem short_projection {p : R} (h : p*p = p) (hp : ‖p‖ < 1) : p = 0 := by
  by_contra hn
  have hle : ‖p‖ ≤ ‖p‖ * ‖p‖ := by
    simpa only [h] using norm_mul_le p p
  exact (lt_irrefl _) (lt_of_le_of_lt hle (by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hp (norm_pos_iff.mpr hn)))

theorem projection_zero_clopen {p : S → R} (hc : Continuous p)
    (hi : ∀ s, p s * p s = p s) : IsClopen {s | p s = 0} := by
  refine ⟨isClosed_eq hc continuous_const,?_⟩
  have hset : {s | p s = 0} = {s | ‖p s‖ < 1} := by
    ext s
    exact ⟨fun h ↦ by change p s = 0 at h; simp [h], short_projection (hi s)⟩
  rw [hset]
  exact isOpen_lt hc.norm continuous_const

theorem projection_propagates [PreconnectedSpace S] {p : S → R} (hc : Continuous p)
    (hi : ∀ s, p s * p s = p s) {s : S} (hs : p s = 0) (t : S) : p t = 0 := by
  have he := (projection_zero_clopen hc hi).eq_univ ⟨s,hs⟩
  change t ∈ {s | p s = 0}
  rw [he]
  exact Set.mem_univ t

end Anchor
end KSFinal
