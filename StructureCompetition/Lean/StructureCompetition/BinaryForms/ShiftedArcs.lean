module

public import StructureCompetition.BinaryForms.CosineProduct

/-! Lift each closed arc by the same integral half-turn as its selected interior point. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ}
variable {u v : ℝ × ℝ}

def arcShift (γ : ℝ) (ξ : ℝ × ℝ → ℝ) (u : ℝ × ℝ) := chart γ (ξ u)-ξ u

def shiftedLeft (γ : ℝ) (ξ : ℝ × ℝ → ℝ) (u : ℝ × ℝ) := u.1+arcShift γ ξ u

theorem arcShift_step (γ : ℝ) (ξ : ℝ × ℝ → ℝ) (h : arcShift γ ξ u<arcShift γ ξ v) :
    arcShift γ ξ u+π≤arcShift γ ξ v := by
  obtain ⟨i,hi⟩ := chart_shift γ (ξ u)
  obtain ⟨j,hj⟩ := chart_shift γ (ξ v)
  rw [zsmul_eq_mul] at hi hj
  unfold arcShift at *
  have he : (j:ℝ)*π < i*π := by linarith only [hi,hj,h]
  have hl : j < i := by exact_mod_cast (mul_lt_mul_iff_left₀ pi_pos).mp he
  have hm : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
  linarith only [hi,hj,mul_le_mul_of_nonneg_right hm pi_pos.le]

theorem CriticalFrame.shifted_order (h : CriticalFrame d P b S)
    (γ : ℝ) (ξ : ℝ × ℝ → ℝ)
    (hu : u∈fullArcs d P b S) (hv : v∈fullArcs d P b S) (hne : u≠v) :
    u.2+arcShift γ ξ u≤shiftedLeft γ ξ v ∨ v.2+arcShift γ ξ v≤shiftedLeft γ ξ u := by
  have gu := (arc_mem.mp hu).1
  have gv := (arc_mem.mp hv).1
  unfold shiftedLeft
  rcases lt_trichotomy (arcShift γ ξ u) (arcShift γ ξ v) with hs|hs|hs
  · left
    linarith only [(h.bounds _ gu.right).2,(h.bounds _ gv.left).1,arcShift_step γ ξ hs]
  · rcases lt_trichotomy u.1 v.1 with he|he|he
    · exact Or.inl (add_le_add (gu.next _ gv.left he) hs.le)
    · exact (hne (gu.unique gv he)).elim
    · exact Or.inr (add_le_add (gv.next _ gu.left he) hs.ge)
  right
  linarith only [(h.bounds _ gv.right).2,(h.bounds _ gu.left).1,arcShift_step γ ξ hs]

theorem CriticalFrame.shifted_next (h : CriticalFrame d P b S)
    (γ : ℝ) (ξ : ℝ × ℝ → ℝ)
    (hu : u∈fullArcs d P b S) (hv : v∈fullArcs d P b S) (hne : u≠v)
    (hle : shiftedLeft γ ξ u≤shiftedLeft γ ξ v) :
    u.2+arcShift γ ξ u≤shiftedLeft γ ξ v := by
  apply (h.shifted_order γ ξ hu hv hne).resolve_right
  exact not_le.mpr (hle.trans_lt (add_lt_add_left (h.arc hv).lt _))

end
end StructureCompetition.BinaryForms
