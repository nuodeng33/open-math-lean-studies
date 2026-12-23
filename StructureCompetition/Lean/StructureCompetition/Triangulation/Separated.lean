module

public import StructureCompetition.Triangulation.Moments

/-! A separating height at each vertex forces equality when projected weights and heights agree. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

namespace Prism

variable {V T : Type} [Fintype V] [Fintype T] {n : ℕ}

variable {h : Level V T n} {z w : V × T → ℝ}

lemma single_mass {v : V} {k : T} (hz : normalized z)
    (hh : ∀ a, 0 < z (v,a) → a = k) (t : T) :
    z (v,t) = if t = k then base z v else 0 := by
  have zero (a : T) (ha : a ≠ k) : z (v,a) = 0 :=
    le_antisymm (not_lt.mp (mt (hh a) ha)) (hz.1 _)
  split
  · next e =>
    subst t
    exact (Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (fun i _ ne => zero i ne)).symm
  exact zero _ ‹_›

lemma below_cut (hz : normalized z) (c : V → T)
    (le : ∀ v t, 0 < z (v,t) → h.value t ≤ h.value (c v)) :
    total h z ≤ weight (h.value ∘ c) (base z) := by
  rw [← over_base]
  exact weighted_le hz.1 fun p => le p.1 p.2

lemma above_cut (hz : normalized z) (c : V → T)
    (le : ∀ v t, 0 < z (v,t) → h.value (c v) ≤ h.value t) :
    weight (h.value ∘ c) (base z) ≤ total h z := by
  rw [← over_base]
  exact weighted_le hz.1 fun p => le p.1 p.2

lemma across_cut (hz : normalized z) (hw : normalized w) (e : base z = base w)
    (u : total h z = total h w) (c : V → T)
    (a : ∀ v t, 0 < z (v,t) → h.value t ≤ h.value (c v))
    (b : ∀ v t, 0 < w (v,t) → h.value (c v) ≤ h.value t) : z = w := by
  have l := below_cut hz c a
  have r := above_cut hw c b
  rw [← e,← u] at r
  have he := l.antisymm r
  rw [← over_base] at he
  have ha (v : V) (t : T) (hp : 0 < z (v,t)) : t = c v := by
    apply h.faithful
    refine (a v t hp).eq_or_lt.resolve_right fun hlt => he.not_lt ?_
    exact weighted_strict hz.1 (fun p => a p.1 p.2) hp hlt
  have hb (v : V) (t : T) (hp : 0 < w (v,t)) : t = c v := by
    apply h.faithful
    symm
    have ge : total h w = weight (fun p => (h.value ∘ c) p.1) w := by
      rw [← u,he,over_base,over_base,e]
    refine (b v t hp).eq_or_lt.resolve_right fun hlt => ge.not_gt ?_
    exact weighted_strict hw.1 (fun p => b p.1 p.2) hp hlt
  funext ⟨v,t⟩
  rw [single_mass hz (ha v),single_mass hw (hb v),e]

end Prism

end
end StructureCompetition.Triangulation
