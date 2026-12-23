module

public import StructureCompetition.ProjectionBands.Choice

/-! Insert each critical-point section, clipped to the current band.
No initial ordering of the sections is needed. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Polynomial RealProjection SemiGeometry Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem subdivide (p : Param E) (D : Finset (Slice E)) (a b : Slice E)
    (hab : ∀ x, a.val x ≤ b.val x)
    (cuts : ∀ x, ∀ t ∈ Ioo (a.val x) (b.val x),
      value (point x) t (derivative p) = 0 → ∃ s ∈ D, s.val x = t) :
    ∃ S : Finset (Slice E), ∀ x, ∀ t ∈ Icc (a.val x) (b.val x),
      value (point x) t p = 0 → ∃ s ∈ S, s.val x = t := by
  induction D using Finset.induction_on generalizing a b with
  | empty =>
    have safe (x : E) (t : ℝ) (ht : t ∈ Ioo (a.val x) (b.val x)) :
        (derivative (p.map (point x))).eval t ≠ 0 := by
      rw [derivative_map]
      intro h
      obtain ⟨s,hs,_⟩ := cuts x t ht h
      exact Finset.notMem_empty s hs
    obtain ⟨s,hs⟩ := choose_slice p a b hab safe
    exact ⟨{s},fun x t ht h => ⟨s,Finset.mem_singleton_self _,hs x t ht h⟩⟩
  | @insert d D _ ih =>
    let u := a.clip b d
    have hl (x : E) : a.val x ≤ u.val x := le_max_left _ _
    have hr (x : E) : u.val x ≤ b.val x := max_le (hab x) (min_le_left _ _)
    have reduce (x : E) (t : ℝ) (ht : t ∈ Ioo (a.val x) (b.val x))
        (hne : u.val x ≠ t) (h : value (point x) t (derivative p) = 0) :
        ∃ s ∈ D, s.val x = t := by
      obtain ⟨s,hs,he⟩ := cuts x t ht h
      rcases Finset.mem_insert.mp hs with eq|hs
      · subst s
        exfalso
        apply hne
        change max (a.val x) (min (b.val x) (d.val x)) = t
        rw [he,min_eq_right ht.2.le,max_eq_right ht.1.le]
      exact ⟨s,hs,he⟩
    obtain ⟨L,hL⟩ := ih a u hl fun x t ht =>
      reduce x t ⟨ht.1,ht.2.trans_le (hr x)⟩ ht.2.ne'
    obtain ⟨R,hR⟩ := ih u b hr fun x t ht =>
      reduce x t ⟨(hl x).trans_lt ht.1,ht.2⟩ ht.1.ne
    refine ⟨L ∪ R,fun x t ht h => ?_⟩
    rcases le_total t (u.val x) with le|le
    · obtain ⟨s,hs,he⟩ := hL x t ⟨ht.1,le⟩ h
      exact ⟨s,Finset.mem_union_left _ hs,he⟩
    obtain ⟨s,hs,he⟩ := hR x t ⟨le,ht.2⟩ h
    exact ⟨s,Finset.mem_union_right _ hs,he⟩

end
end StructureCompetition.ProjectionBands
