module

public import StructureCompetition.SignedGluing.SameInput

/-!
# Transporting a genuine square to the common prefix

SIGNED-GLUING.md §2. The data bound K depends on the given compact
set. The target prefix and its residue can be chosen before the square.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def transportFactor (K : ℝ) := chartFactor (max K (inputBound K))

variable {P Q : Prefix} {q : Quad} {σ : Bool} {K η e d : ℝ}

theorem transport_one (hP : residue P = choice σ η e) (hQ : 0 ≤ orient σ (residue Q))
    (he : 0 < e) (hh : Q.h ≠ 0) (hK : |Q.h|⁻¹ ≤ K) (hb : RowBound K (sqRows Q q))
    (hu : |P.u-Q.u| ≤ d) (hv : |P.v-Q.v| ≤ d)
    (hu' : |P.u-Q.u| ≤ d*√(max |η| e)) (hv' : |P.v-Q.v| ≤ d*√(max |η| e))
    (hh' : |P.h-Q.h| ≤ d*√(max |η| e)) (hr : |residue P-residue Q| ≤ d*√(max |η| e)) :
    ∃ w : Quad, RowClose (transportFactor K*d) (sqRows P w) (sqRows Q q) := by
  let r := √(max |η| e)
  have hr' : 0 < r := Real.sqrt_pos.mpr (lt_max_of_lt_right he)
  have hd := (abs_nonneg _).trans hu
  have hk := (abs_nonneg _).trans hb.p
  by_cases hB : r*q.b^2 ≤ 1
  · have hm := chartFactor_one (hk.trans (le_max_left _ (inputBound K)))
    exact ⟨q,(small_input hd hB hu' hv' hh').mono (le_mul_of_one_le_left hd hm)⟩
  have hn : q.b ≠ 0 := by
    rintro hz
    simp [hz] at hB
  have hp := sq_pos_of_ne_zero hn
  have hs : 0 < 1/q.b^2 := one_div_pos.mpr hp
  have ht : 1/q.b^2 ≤ r := (div_le_iff₀ hp).mpr (le_of_not_ge hB)
  obtain ⟨t,ht',_,hst,hrt⟩ := signed_ratio hQ hs ht
  rw [← hP] at hst hrt
  have hD := (div_le_iff₀ hr').mpr hr
  obtain ⟨w,hw⟩ := realize_chart P (q.a*q.b) (sqRows Q q).x (sqRows Q q).y ht'
  refine ⟨w,?_⟩
  rw [hw,recast_square Q hn]
  exact chart_move ((bound_input hh hK hb).trans (le_max_right K _))
    (hb.x.trans (le_max_left _ _)) (hb.y.trans (le_max_left _ _)) hu hv
    (hst.trans hD) (hrt.trans hD)

end
end StructureCompetition.SignedGluing
