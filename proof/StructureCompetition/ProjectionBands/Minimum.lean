module

public import StructureCompetition.SemiGeometry.Parameters

/-! With no critical point in the interior, the minimum of the squared
polynomial picks out a unique point even when the interval misses all roots. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Polynomial RealProjection SemiGeometry Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def Best (p : ℝ[X]) (a b y : ℝ) :=
  y ∈ Icc a b ∧ ∀ z ∈ Icc a b, (p.eval y)^2 ≤ (p.eval z)^2

variable {p : ℝ[X]} {a b y z : ℝ}

lemma best_exists (p : ℝ[X]) (h : a ≤ b) : ∃ y, Best p a b y := by
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h)
    ((p.differentiable.continuous.pow 2).continuousOn)
  exact ⟨y,hy,fun _ ht => hm ht⟩

lemma Best.not_lt (h : Best p a b y) (g : Best p a b z)
    (safe : ∀ t ∈ Ioo a b, (derivative p).eval t ≠ 0) (lt : y < z) : False := by
  obtain ⟨t,ht,hs⟩ := slope_match (p := p) lt
  have ne : p.eval z ≠ p.eval y := fun e =>
    safe t ⟨h.1.1.trans_lt ht.1,ht.2.trans_le g.1.2⟩ (hs.zero.mp (sub_eq_zero.mpr e))
  have he := le_antisymm (g.2 _ h.1) (h.2 _ g.1)
  have opp := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left ne
  have hr : (0:ℝ) ∈ (fun t => p.eval t) '' Icc y z := by
    rcases le_total (p.eval y) 0 with hn|hp
    · exact intermediate_value_Icc lt.le p.differentiable.continuous.continuousOn
        ⟨hn,by change 0 ≤ p.eval z; rw [opp]; exact neg_nonneg.mpr hn⟩
    exact intermediate_value_Icc' lt.le p.differentiable.continuous.continuousOn
      ⟨by change p.eval z ≤ 0; rw [opp]; exact neg_nonpos.mpr hp,hp⟩
  obtain ⟨u,hu,hu'⟩ := hr
  have low := h.2 u (Icc_subset_Icc h.1.1 g.1.2 hu)
  change p.eval u = 0 at hu'
  have hz : p.eval y = 0 := by
    rw [hu',zero_pow (by decide : 2 ≠ 0)] at low
    exact sq_eq_zero_iff.mp (le_antisymm low (sq_nonneg _))
  exact ne (by rw [opp,hz,neg_zero])

lemma Best.unique (h : Best p a b y) (g : Best p a b z)
    (safe : ∀ t ∈ Ioo a b, (derivative p).eval t ≠ 0) : y = z :=
  le_antisymm (le_of_not_gt (g.not_lt h safe)) (le_of_not_gt (h.not_lt g safe))

end
end StructureCompetition.ProjectionBands
