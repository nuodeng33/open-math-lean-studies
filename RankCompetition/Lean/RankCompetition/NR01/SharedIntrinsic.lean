module

public import RankCompetition.NR01.SharedShift
public import StructureCompetition.SemiGeometry.Realization

/-!
Stable and robust menu costs for two banks with disjoint column supports. The lower bound is transferred through Chapter 7. The test set and the fixed parameter space depend on j.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition StructureCompetition.SemiGeometry StructureCompetition.RealProjection Set Topology
open scoped Classical

namespace RankCompetition.NR01.Shared

variable {n j r : ℕ} {B : Fin n → Fin n → ℝ}

/-- P1 gives a quantitative lower bound even when the presenting space is
unbounded and is unrelated to the Euclidean coordinates of the factors. -/
theorem all_models (hn : 3 ≤ n) (hj : 1 ≤ j) (hr : r ≤ prediction n-1)
    (ha : menuValue (slack n) r 2 = 0) {δ : ℝ}
    (h : dist (columns (slack n)) (columns B) ≤ δ)
    (Q : Type) [TopologicalSpace Q] (q : Q → source n j r)
    (hc : Continuous q) (hs : Function.Surjective q)
    [Nonempty (ConnectedComponents (robustLocus (emit n j r ∘ q)))] :
    buffer n - δ ≤ W_R (emit n j r ∘ q) (tests B j) j := by
  have := has_component hn ha j
  exact (moved hn hj hr ha h).trans
    ((theorem1_simultaneous_minimum (emit n j r)).1 Q q hc hs
      (compact_tests _ _) (tests_ne _ _) j hj)

/-- With a semialgebraic presentation one may charge the adaptive
benchmark to the same presenting space as the robust menu. -/
theorem same_model (hn : 3 ≤ n) (hj : 1 ≤ j) (hr : r ≤ prediction n-1)
    (ha : menuValue (slack n) r 2 = 0) {δ : ℝ}
    (h : dist (columns (slack n)) (columns B) ≤ δ)
    {Q : Type*} [TopologicalSpace Q] {q : Q → source n j r}
    (hq : Presents Subtype.val q) :
    W_inf_R (emit n j r ∘ q) (tests B j) ≤ δ ∧
      buffer n - δ ≤ W_R (emit n j r ∘ q) (tests B j) j := by
  have : Nonempty (source n j r) := by
    obtain ⟨x,_⟩ := reachable (j:=j) hn ha (mem_range_self (Equiv.refl _))
    exact ⟨x⟩
  have ht := presentation_adaptive IsEmbedding.subtypeVal (diagram n j r) (cont n j r) hq
    (tests B j)
  have hm := adaptive IsEmbedding.subtypeVal (cont n j r) (diagram n j r) (tests B j)
  rw [ht.1,← hm.2]
  exact ⟨adaptive_close hn ha h j,(moved hn hj hr ha h).trans
    (presentation_lower IsEmbedding.subtypeVal (diagram n j r) (cont n j r) hq
      (compact_tests _ _) (tests_ne _ _) hj).1⟩

/-- One radius works for every finite menu size. The tested matrices
have n rows, with each input column supplied 2^j times in arbitrary order. -/
def Uniform (n r : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ j : ℕ, 1 ≤ j → ∀ B : Fin n → Fin n → ℝ,
    dist (columns (slack n)) (columns B) ≤ ε →
    W_inf_M (emit n j r) (tests B j) ≤ ε ∧
    2 * ε ≤ W_M (emit n j r) (tests B j) j ∧
    (∀ (Q : Type) [TopologicalSpace Q] (q : Q → source n j r),
      Continuous q → Function.Surjective q →
      ∀ [Nonempty (ConnectedComponents (robustLocus (emit n j r ∘ q)))],
        2 * ε ≤ W_R (emit n j r ∘ q) (tests B j) j) ∧
    ∀ (Q : Type) [TopologicalSpace Q] (q : Q → source n j r), Presents Subtype.val q →
      W_inf_R (emit n j r ∘ q) (tests B j) ≤ ε ∧
      2 * ε ≤ W_R (emit n j r ∘ q) (tests B j) j

theorem uniform_of_exact (hn : 3 ≤ n) (hr : r ≤ prediction n-1)
    (ha : menuValue (slack n) r 2 = 0) (he : Exact n (prediction n)) :
    Uniform n r := by
  have hb := (buffer_positive hn).mpr he
  let ε := buffer n / 3
  have hl : 2 * ε ≤ buffer n - ε := by unfold ε; linarith
  refine ⟨ε,div_pos hb (by norm_num),?_⟩
  intro j hj A hA
  refine ⟨adaptive_close hn ha hA j,hl.trans (moved hn hj hr ha hA),?_,?_⟩
  · intro Q _ q hc hs _
    exact hl.trans (all_models hn hj hr ha hA Q q hc hs)
  intro Q _ q hq
  obtain ⟨a,b⟩ := same_model hn hj hr ha hA hq
  exact ⟨a,hl.trans b⟩

end RankCompetition.NR01.Shared
