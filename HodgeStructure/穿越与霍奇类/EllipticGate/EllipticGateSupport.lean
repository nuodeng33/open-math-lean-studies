import EllipticGatePlan
import SupportMenu

open Set Filter Topology Module StructureCompetition SupportChoice
noncomputable section
namespace EllipticGate

variable {I H T B : Type} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  (s : System ℂ H I) (π : H →ₗ[ℂ] T) (m : B → Set I)

def response (b : B) : Submodule ℂ T := output s π (m b)

theorem finite_response [Finite I] : (range (response s π m)).Finite := by
  apply (finite_range (output s π)).subset
  rintro _ ⟨b,rfl⟩
  exact ⟨m b,rfl⟩

variable [TopologicalSpace B]

def closedHits : Prop := ∀ i, IsClosed {b | i ∈ m b}

theorem upper_hits [Finite I] (hc : closedHits m) (b : B) :
    ∀ᶠ b' in 𝓝 b, m b' ⊆ m b := by
  change ∀ᶠ b' in 𝓝 b, ∀ i, i ∈ m b' → i ∈ m b
  apply eventually_all.mpr
  intro i
  by_cases hi : i ∈ m b
  · exact Eventually.of_forall fun _ _ => hi
  · filter_upwards [(hc i).isOpen_compl.mem_nhds hi] with c h
    exact fun h' => (h h').elim

theorem upper_response [Finite I] (hc : closedHits m) :
    Upper (response s π m) :=
  fun b => (upper_hits m hc b).mono fun _ hx => growing s π hx

end EllipticGate
