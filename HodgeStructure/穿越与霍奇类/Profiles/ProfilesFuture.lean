import ProfilesLimit

open Set StructureCompetition
open scoped Classical Topology
noncomputable section
namespace Profiles

variable {U I : Type} [TopologicalSpace U] [Fintype I]
variable {S : U → Set I} {u : U} {z : I → ℝ}

def centre (S : U → Set I) (u : U) : Island S :=
  island (Classical.choose_spec (larger S u)).2

instance has_island [Nonempty U] : Nonempty (Island S) :=
  ⟨centre S (Classical.arbitrary U)⟩

theorem cell_zero (S : U → Set I) (u : U) :
    (0 : I → ℝ) ∈ closure (span S (centre S u)) :=
  limits (Classical.choose_spec (larger S u)).2 (fun _ _ => rfl) (fun _ => le_rfl)

theorem cell_at {i : I} (h : i ∈ S u) :
    unit i ∈ closure (span S (centre S u)) := by
  apply limits (Classical.choose_spec (larger S u)).2
  · intro j hj
    apply ite_eq_right
    rintro rfl
    exact hj ((Classical.choose_spec (larger S u)).1 h)
  · intro j
    unfold unit
    split <;> simp

theorem cell_hit {i : I} (h : i ∈ S u) :
    strategyErr (span S) (centre S u) (unit i) = 0 :=
  Metric.infDist_zero_of_mem (cell_at h)

end Profiles
