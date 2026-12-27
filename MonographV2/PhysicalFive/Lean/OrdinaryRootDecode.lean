import Roots

/-! Labeling the three isolated finite roots of the original eliminant. -/
namespace StructureCompetition.Physical45.CompensationRoots.BoxCheck.Four
open Set
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 900000

structure AtRoot (z : Roots) : Prop where
  hy : z.x0 ∈ Ioo lo hi
  hp : Phi z.x0 = 0
  finite : ∀ u, finiteTest z.x0 u = 0 ↔ u = z.x1 ∨ u = z.x2 ∨ u = z.x3

theorem root_exists : ∃ z : Roots, AtRoot z := by
  obtain ⟨y,hy,hp,_⟩ := phi_unique
  obtain ⟨z,heq,hf⟩ := physical_roots hp
  exact ⟨z,by rw [← heq] at hy hp hf; exact ⟨hy,hp,hf⟩⟩

theorem physical_root_bounds (z : Roots) :
    z.x1 < 0 ∧ 0 < z.x2 ∧ z.x2 < 1 ∧ 1 < z.x3 := by
  have h1 := z.h1.2
  have h2 := z.h2.1
  have h3 := z.h2.2
  have h4 := z.h3.1
  unfold scale at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  exact ⟨by linarith only [h1],by linarith only [h2],by linarith only [h3],by linarith only [h4]⟩

theorem root_nonzero0 (z : Roots) : z.x1 ≠ 0 := (physical_root_bounds z).1.ne
theorem root_nonzero1 (z : Roots) : z.x2 ≠ 0 := (physical_root_bounds z).2.1.ne'
theorem root_nonzero2 (z : Roots) : z.x3 ≠ 0 :=
  (zero_lt_one.trans (physical_root_bounds z).2.2.2).ne'

def finitePos (z : Roots) : Fin 3 → ℝ := ![z.x1⁻¹,z.x2⁻¹,z.x3⁻¹]

theorem finite_pos_bounds (z : Roots) :
    finitePos z 0 < 0 ∧ 0 < finitePos z 2 ∧ finitePos z 2 < finitePos z 1 := by
  obtain ⟨h1,h2,h3,h4⟩ := physical_root_bounds z
  exact ⟨inv_neg_iff.mpr h1,inv_pos.mpr (zero_lt_one.trans h4),
    (inv_lt_inv₀ (zero_lt_one.trans h4) h2).mpr (h3.trans h4)⟩

theorem finite_pos_distinct (z : Roots) : Function.Injective (finitePos z) := by
  obtain ⟨ha,hb,hc⟩ := finite_pos_bounds z
  have h := ha.trans hb
  have h' := h.trans hc
  intro i j he
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (h'.ne he)
  · exact False.elim (h.ne he)
  · exact False.elim (h'.ne he.symm)
  · rfl
  · exact False.elim (hc.ne he.symm)
  · exact False.elim (h.ne he.symm)
  · exact False.elim (hc.ne he)
  · rfl

theorem finite_test (z : Roots) (r : AtRoot z) (i : Fin 3) :
    finiteTest z.x0 (finitePos z i)⁻¹ = 0 := by
  rw [r.finite]
  fin_cases i <;> simp [finitePos]

#print axioms root_exists
#print axioms physical_root_bounds
#print axioms finite_pos_distinct
#print axioms finite_test
end
end StructureCompetition.Physical45.CompensationRoots.BoxCheck.Four

namespace MF25.FinitePair

def left : Fin 3 → Fin 3 := ![0,0,1]
def right : Fin 3 → Fin 3 := ![1,2,2]

theorem left_lt_right (i : Fin 3) : left i < right i := by decide +revert

end MF25.FinitePair
