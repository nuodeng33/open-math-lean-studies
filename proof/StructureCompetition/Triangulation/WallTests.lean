module

public import StructureCompetition.Triangulation.VerticalUnique

/-! Inside a cell, no wall passes between two labels of the support. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

namespace Prism

variable {V T : Type} [Fintype V] [Fintype T] {n : ℕ}

variable {h : Level V T n} {K : Set (V → ℝ)} {z w : V × T → ℝ}

lemma halves (hz : z ∈ domain h K) (i : Fin (n+1)) :
    (∀ v t, 0 < z (v,t) → h.value t ≤ level h i v) ∨
    (∀ v t, 0 < z (v,t) → level h i v ≤ h.value t) := by
  obtain ⟨_,_,a,b,p,e,cell⟩ := hz
  rcases e.2 i with lt | ge
  · exact Or.inr fun v t hp => (h.ordered v lt).trans (cell.range e.1 v t hp).1
  exact Or.inl fun v t hp => (cell.range e.1 v t hp).2.trans (h.ordered v ge)

lemma in_region (hz : z ∈ domain h K) : (base z,total h z) ∈ region K (floorAt h) := by
  obtain ⟨hn,hk,a,b,p,e,cell⟩ := hz
  refine ⟨hk,above_cut hn (h.key 0) ?_,below_cut hn (h.key (Fin.last n)) ?_⟩
  · exact fun v t hp => (h.ordered v (Fin.zero_le a)).trans (cell.range e.1 v t hp).1
  exact fun v t hp => (cell.range e.1 v t hp).2.trans (h.ordered v (Fin.le_last b))

lemma below_iff (hz : z ∈ domain h K) (i : Fin (n+1)) :
    total h z < floorAt h i (base z) ↔ ∃ a ∈ support z, h.value a.2 < level h i a.1 := by
  constructor
  · intro lt
    by_contra! ge
    exact lt.not_ge (above_cut hz.1 (h.key i) (fun v t ht => ge (v,t) ht))
  rintro ⟨⟨v,t⟩,hp,lt⟩
  rcases halves hz i with le|ge
  · rw [floorAt,← over_base]
    exact weighted_strict hz.1.1 (fun p => le p.1 p.2) hp lt
  exact (lt.not_ge (ge _ _ hp)).elim

lemma above_iff (hz : z ∈ domain h K) (i : Fin (n+1)) :
    floorAt h i (base z) < total h z ↔ ∃ a ∈ support z, level h i a.1 < h.value a.2 := by
  constructor
  · intro lt
    by_contra! ge
    exact lt.not_ge (below_cut hz.1 (h.key i) (fun v t ht => ge (v,t) ht))
  rintro ⟨⟨v,t⟩,hp,lt⟩
  rcases halves hz i with le|ge
  · exact (lt.not_ge (le _ _ hp)).elim
  rw [floorAt,← over_base]
  exact weighted_strict hz.1.1 (fun p => ge p.1 p.2) hp lt

omit [Fintype T] in
lemma floor_equal (h : Level V T n) {x : V → ℝ} (hx : normalized x) (i j : Fin (n+1)) :
    floorAt h i x = floorAt h j x ↔ ∀ v ∈ support x, level h i v = level h j v := by
  constructor
  · intro e v hpos
    rcases le_total i j with ij|ji
    · exact (h.ordered v ij).eq_or_lt.resolve_right fun lt => e.not_lt
        (weighted_strict hx.1 (fun t _ => h.ordered t ij) hpos lt)
    symm
    exact (h.ordered v ji).eq_or_lt.resolve_right fun lt => e.not_gt
      (weighted_strict hx.1 (fun t _ => h.ordered t ji) hpos lt)
  intro he
  apply Finset.sum_congr rfl
  intro v _
  rcases (hx.1 v).eq_or_lt with eq|lt
  · simp [← eq]
  rw [he v lt]

end Prism

end
end StructureCompetition.Triangulation
