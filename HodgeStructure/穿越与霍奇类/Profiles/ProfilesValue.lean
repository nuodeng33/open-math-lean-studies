import ProfilesMiss

open Set StructureCompetition
open scoped Classical Topology
noncomputable section
namespace Profiles

variable {U I : Type} [TopologicalSpace U] [Fintype I]
variable {S : U → Set I} {u : U} {z : I → ℝ}

variable [Nonempty I] [Nonempty U] {j : ℕ}

def tests (I : Type) := range (unit (I:=I))

def served (S : U → Set I) (j : ℕ) : Prop :=
  ∃ T : Finset U, T.card ≤ j ∧ ∀ i, ∃ u ∈ T, i ∈ S u

theorem compact (I : Type) [Fintype I] : IsCompact (tests I) :=
  (Set.finite_range _).isCompact

theorem nonempty (I : Type) [Nonempty I] : (tests I).Nonempty := range_nonempty _

omit [Nonempty I] [Nonempty U] in
theorem approx (S : U → Set I) (u : U) (i : I) :
    strategyErr (span S) (centre S u) (unit i) ≤ 1 := by
  apply le_trans (Metric.infDist_le_dist_of_mem (cell_zero S u))
  apply (dist_pi_le_iff zero_le_one).mpr
  intro j
  by_cases h : j=i
  · simp [unit,h]
  · simp [unit,h]

theorem below (S : U → Set I) (hj : 1 ≤ j) : W_M (out S) (tests I) j ≤ 1 := by
  let u : U := Classical.arbitrary U
  let T := ({centre S u} : Finset (Island S))
  have t : T.Nonempty := Finset.singleton_nonempty _
  have w : T.card ≤ j := by simpa [T] using hj
  apply le_trans (W_le_menuErr (span S) (compact I) (nonempty I) T t w)
  apply (menuErr_le_iff _ (nonempty I) T t _ (compact I)).2
  rintro _ ⟨i,rfl⟩
  exact le_trans (Finset.inf'_le _ (Finset.mem_singleton_self _)) (approx S u i)

end Profiles
