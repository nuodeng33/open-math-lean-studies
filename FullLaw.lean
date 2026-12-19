module

public import Scores
public import Approximation

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- Any rounded law and dictionary net with the precise paper tolerances.
    Dictionaries carry the max of the Euclidean column distances. -/
structure Scheme (lam : ℝ) (μ : Measure E) (m : ℕ) where
  P : ∀ l, Rounded μ (tau l)
  D : ℕ → Finset (Dict E m)
  cover : ∀ l U, ∃ W ∈ D l, dist U W ≤ mesh lam (P l).B (tau l)

theorem scheme_exists [FiniteDimensional ℝ E] (hμ : Moment μ) (hl : 0 < lam) (m : ℕ) :
    Nonempty (Scheme lam μ m) := by
  let P := fun l => Classical.choice (rounded_exists hμ (tau_pos l))
  have hh (l : ℕ) : ∃ D : Finset (Dict E m), ∀ U, ∃ W ∈ D,
      dist U W ≤ mesh lam (P l).B (tau l) := by
    have hr := mesh_pos hl (P l).cutoff (tau_pos l)
    obtain ⟨D,_,hD,h⟩ := (isCompact_univ (X := Dict E m)).finite_cover_balls hr
    refine ⟨hD.toFinset,fun U => ?_⟩
    obtain ⟨W,hW,h'⟩ := mem_iUnion₂.mp (h (mem_univ U))
    exact ⟨W,hD.mem_toFinset.mpr hW,(Metric.mem_ball.mp h').le⟩
  choose D hD using hh
  exact ⟨P,D,hD⟩

variable [IsProbabilityMeasure μ]

def Scheme.grid (S : Scheme lam μ m) (hμ : Moment μ) (hl : 0 < lam) :
    Grid (objective (m := m) lam μ) where
  D := S.D
  F' l := (S.P l).discrete lam
  ρ l := mesh lam (S.P l).B (tau l)
  small _ := min_le_left _ _
  net := S.cover
  uniform l := (S.P l).uniform hμ hl (tau_pos l) (Rounded.tau_le_one l)
  nearby l _ _ := (S.P l).near hl (tau_pos l) (Rounded.tau_le_one l)

variable [FiniteDimensional ℝ E] [Nonempty (Dir E)]

/-- The original finite sum with masses of the cells, not a black-box
    oracle for the population objective. -/
def Scheme.costAt (S : Scheme lam μ m) (l : ℕ) (U : Dict E m) :=
  ∑ x ∈ (S.P l).finite.toFinset, μ.real {y | (S.P l).R y = x} * loss lam x U

def Scheme.Test (S : Scheme lam μ m) (s : Dict E m → ℝ) :=
  ∀ j : ℕ, 1 ≤ j → ∃ l : ℕ, 1 ≤ l ∧ ∃ V ∈ S.D l, (∀ W ∈ S.D l, S.costAt l V ≤ S.costAt l W) ∧
    ∀ W ∈ S.D l, 1 / (j:ℝ) - mesh lam (S.P l).B (tau l) ≤ s W →
      S.costAt l V + tau l < S.costAt l W - ((2 : ℕ) : ℝ) * tau l

theorem to_test (hl : 0 < lam) (hμ : Moment μ) (S : Scheme lam μ m) (s : Dict E m → ℝ) :
    (S.grid hμ hl).Test s ↔ S.Test s := by
  let G := S.grid hμ hl
  have he (l) (V) : G.F' l V = S.costAt l V := (S.P l).discrete_formula lam V
  constructor
  · intro ht j hj
    obtain ⟨l,hl',h⟩ := ht j hj
    obtain ⟨V,hV,hv⟩ := Finset.exists_mem_eq_inf' (G.net_nonempty l) (G.F' l)
    have hm : G.L l = S.costAt l V := hv.trans (he l V)
    refine ⟨l,hl',V,hV,fun W hW => ?_,fun W hW hs => ?_⟩
    · rw [← hm, ← he]
      exact Finset.inf'_le _ hW
    rw [← hm, ← he]
    exact h W hW hs
  intro ht j hj
  obtain ⟨l,hl',V,hV,_,h⟩ := ht j hj
  refine ⟨l,hl',fun W hW hs => ?_⟩
  have hmin : G.L l ≤ S.costAt l V := (Finset.inf'_le (G.F' l) (show V ∈ G.D l from hV)).trans_eq (he l V)
  change G.L l + tau l < G.F' l W - 2 * tau l
  rw [he]
  have hmin' : G.L l + tau l ≤ S.costAt l V + tau l := add_le_add hmin le_rfl
  exact hmin'.trans_lt (h W hW hs)

theorem theorem_two (hl : 0 < lam) (hμ : Moment μ) (S : Scheme lam μ m)
    {s : Dict E m → ℝ} (hs : LipschitzWith 1 s) :
    (∀ U, Optimal lam μ U → s U ≤ 0) ↔ S.Test s :=
  ((S.grid hμ hl).full_test (continuous_objective hl hμ) hs).trans (to_test hl hμ S s)

theorem recover_full [NeZero m] (hl : 0 < lam) (hμ : Moment μ) (S : Scheme lam μ m)
    (V : Dict E m) (ε : ℝ) :
    (∀ U, Optimal lam μ U → Recovers V U ε) ↔ S.Test (recoverScore V ε) := by
  simp_rw [← recover_test]
  exact theorem_two hl hμ S (recover_lip V ε)

theorem merge_full (hl : 0 < lam) (hμ : Moment μ) (S : Scheme lam μ m) (hn : ¬ FitsBudget lam μ m)
    (V : Dict E m) (ε δ : ℝ) (hm : 2 ≤ m) :
    (∀ U, Optimal lam μ U → LiveMerge lam μ V U ε δ) ↔ S.Test (mergeScore V ε δ hm) := by
  rw [← theorem_two hl hμ S (merge_lip V ε δ hm)]
  exact forall_congr' fun _ => forall_congr' fun h => (nonradial_merge hl hμ hn h V ε δ hm).symm

#print axioms scheme_exists
#print axioms theorem_two
#print axioms recover_full
#print axioms merge_full
end Dictionary
