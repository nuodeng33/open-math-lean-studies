module

public import AScalar.Candidate

/-! MEAN-PAIR. The closure of the zero-penalty candidates is the full closed A chart. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


open Filter Topology Set

def coeffs (n : ℕ) (p : ℝ[X]) : Coeff n := asEuclidean n (vec n p)

def outputs : Set (Coeff 32) := { y | ∃ p : ℝ[X], Path p ∧ y = coeffs 32 p }
def exactSet : Set (Coeff 32) :=
  { y | ∃ z : Candidate, z.R = 0 ∧ y = coeffs 32 z.image }
def KA : Set (Coeff 32) := closure outputs

theorem exact_subset : exactSet ⊆ outputs := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,z.exact_path hz,rfl⟩

lemma exact_nonempty : exactSet.Nonempty := by
  obtain ⟨z,hz⟩ := candidate_exists
  exact ⟨_,z,hz,rfl⟩

lemma actual_nonempty : outputs.Nonempty := exact_nonempty.mono exact_subset

lemma Frame.at_zero (x : Frame) (α τ : ℝ) :
    Tendsto (fun t => coeffs 32 (act α τ (x.vary t).output)) (𝓝[≠] (0:ℝ))
      (𝓝 (coeffs 32 (act α τ x.output))) := by
  have h : Continuous (fun t => coeffs 32 (act α τ (x.vary t).output)) :=
    (asEuclidean 32).continuous.comp ((x.cont_act α τ).vec 32)
  simpa only [ContinuousWithinAt,x.vary_zero] using h.continuousWithinAt
    (x := 0) (s := {0}ᶜ)

theorem actual_dense : outputs ⊆ closure exactSet := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨α,τ,hα,x,rfl⟩ := hp.frame
  apply isClosed_closure.mem_of_tendsto (x.at_zero α τ)
  filter_upwards [x.nearby] with t ht
  obtain ⟨z,hz,h⟩ := (x.vary t).candidate ht hα τ
  exact subset_closure ⟨z,hz,by rw [h]⟩

theorem zero_penalty_dense : closure exactSet = KA :=
  le_antisymm (closure_mono exact_subset) (closure_minimal actual_dense isClosed_closure)

end
end MultiplicationBudget.AScalar
