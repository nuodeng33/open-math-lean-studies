import TwinRowsTotals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

namespace TwinRows

open Finset Function Filter Topology
open scoped Classical

theorem stable_part {z h : ℝ} (hl : 0 < Int.fract z + h) (hr : Int.fract z + h < 1) :
    Int.fract (z + h) = Int.fract z + h ∧ Int.fract (z + h) ≠ 0 := by
  have hh : z + h = (Int.fract z + h) + (⌊z⌋ : ℝ) := by
    linarith [Int.fract_add_floor z]
  rw [hh,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨hl.le,hr⟩]
  exact ⟨rfl,hl.ne'⟩

theorem near {z : ℝ} (hz : Int.fract z ≠ 0) (b : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, Int.fract (z + t*b) = Int.fract z + t*b ∧
      Int.fract (z + t*b) ≠ 0 := by
  have hd : Continuous (fun t : ℝ => Int.fract z + t*b) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hm : Int.fract z + 0*b ∈ Set.Ioo (0:ℝ) 1 := by
    simpa using And.intro (lt_of_le_of_ne' (Int.fract_nonneg z) hz) (Int.fract_lt_one z)
  filter_upwards [hd.continuousAt (isOpen_Ioo.mem_nhds hm)] with t ht
  exact stable_part ht.1 ht.2

end TwinRows
