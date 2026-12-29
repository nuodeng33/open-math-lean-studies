import HalfProper
import SupportMenu

noncomputable section
open Finset StructureCompetition SupportChoice
namespace HalfTest

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace J] [Nonempty J]

def profile (j : ℕ) : ℝ :=
  if j = 1 then 1/2 else if j = 2 then 1/6 else 0

variable (U : J → Submodule ℂ (V ι))

omit [TopologicalSpace J] in
theorem profile_eq (hp : ∀ a, Proper (rows U a)) (h2 : Pair (rows U)) (h3 : Triple (rows U)) :
    (∀ j ≥ 1, W (rows U) (cube ι) j = profile j) ∧ W_inf (rows U) (cube ι) = 0 := by
  obtain ⟨h,k,l,m⟩ := curve (fun a => ⟨0,(U a).zero_mem⟩)
    (fun a => getNormal (hp a)) h2 h3
  refine ⟨fun j hj => ?_,m⟩
  unfold profile
  split
  · subst j; exact h
  split
  · subst j; exact k
  exact l j (by omega)

theorem intrinsic (hu : Upper U) (hf : (Set.range U).Finite)
    (hp : ∀ a, Proper (rows U a)) (h2 : Pair (rows U)) (h3 : Triple (rows U))
    {j : ℕ} (hj : 1 ≤ j) :
    W_R (out U) (cube ι) j = profile j ∧ W_M (out U) (cube ι) j = profile j ∧
    ∀ (D : Type) [TopologicalSpace D] (q : D → Pts U),
      Continuous q → Function.Surjective q →
      (Nonempty (ConnectedComponents (robustLocus (out U ∘ q))) →
         profile j ≤ W_R (out U ∘ q) (cube ι) j) ∧
      (Nonempty (ConnectedComponents (stableCore (out U ∘ q))) →
         profile j ≤ W_M (out U ∘ q) (cube ι) j) := by
  rw [← (profile_eq U hp h2 h3).1 j hj]
  exact SupportChoice.minimum U hu hf compact inhabited hj

end HalfTest
