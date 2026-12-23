module

public import StructureCompetition.Transition45.ProperTest

/-! A single interior witness separates all visible shapes and excludes every zero of a prescribed analytic guard. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P S I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup S] [NormedSpace ℝ S] {U : Set P} {m : I → P → S} {k : I → P → ℝ}
    {x : P}

def Sees (m : I → P → S) (k : I → P → ℝ) (x : P) :=
  (∀ i j, i ≠ j → m i x ≠ m j x) ∧ ∀ i, k i x ≠ 0

theorem analytic_witness [Finite I] (ho : IsOpen U) (hc : IsPreconnected U)
    (hm : ∀ i, AnalyticOnNhd ℝ (m i) U) (hk : ∀ i, AnalyticOnNhd ℝ (k i) U)
    (hx : x ∈ U) (h : Sees m k x) : Generic U (Sees m k) := by
  unfold Sees
  refine Generic.and ho (Generic.all ho fun i => Generic.all ho fun j => ?_)
    (Generic.all ho fun i => analytic_guard hc (hk i) hx (h.2 i))
  by_cases eq : i = j
  · exact Generic.trivial fun _ ne => (ne eq).elim
  simp only [ne_eq,eq,not_false_eq_true,true_implies]
  exact
    analytic_test hc (hm i) (hm j) hx (h.1 i j eq)

omit [NormedSpace ℝ P] [NormedSpace ℝ S] in
theorem Sees.near [Finite I] (hm : ∀ i, ContinuousAt (m i) x)
    (hk : ∀ i, ContinuousAt (k i) x) (h : Sees m k x) : ∀ᶠ q in 𝓝 x, Sees m k q := by
  refine Eventually.and (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
    (eventually_all.mpr fun i => (hk i).eventually_ne (h.2 i))
  by_cases eq : i = j
  · exact Eventually.of_forall fun _ ne => (ne eq).elim
  exact ((hm i).sub (hm j) |>.eventually_ne (sub_ne_zero.mpr (h.1 i j eq))).mono
    fun _ h _ => sub_ne_zero.mp h

end
end StructureCompetition.Transition45
