module

public import WitnessCodes.Reach
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
namespace MultiplicationBudget.WitnessCodes
open WitnessRows WitnessSampling Finset Module
noncomputable section

variable {h r : ℕ} {p : Fin r → Edge h} {a b c : Fin h}
  {F E : Finset (Fin r)} {i : Fin r}

def incidence (p : Fin r → Edge h) (i : Fin r) : Module.Dual ℚ (Fin h → ℚ) :=
  LinearMap.proj (R := ℚ) (φ := fun _ : Fin h => ℚ) (p i).2 - LinearMap.proj (R := ℚ) (φ := fun _ : Fin h => ℚ) (p i).1

lemma incidence_apply (z : Fin h → ℚ) : incidence p i z = z (p i).2-z (p i).1 := rfl

theorem small_span (p : Fin r → Edge h) :
    ∃ F : Finset (Fin r), F.card ≤ h ∧ spans p F := by
  obtain ⟨κ,a,inj,equal,li⟩ := exists_linearIndependent' ℚ (incidence p)
  let := Fintype.ofInjective a inj
  refine ⟨univ.image a,?_,?_⟩
  · have hc := li.fintype_card_le_finrank
    rw [card_image_of_injective _ inj,card_univ]
    simpa using hc
  intro z fixed i
  let L : Module.Dual ℚ (Fin h → ℚ) →ₗ[ℚ] ℚ := LinearMap.applyₗ z
  have gen : Set.range (incidence p ∘ a) ⊆ LinearMap.ker L := by
    rintro _ ⟨v,rfl⟩
    exact LinearMap.mem_ker.mpr (show incidence p (a v) z = 0 by
      rw [incidence_apply,sub_eq_zero]
      exact fixed _ (mem_image_of_mem _ (mem_univ _)))
  have inc := Submodule.span_le.mpr gen
  rw [equal] at inc
  have zero : incidence p i z = 0 :=
    LinearMap.mem_ker.mp (inc (Submodule.subset_span (Set.mem_range_self i)))
  exact sub_eq_zero.mp zero

theorem forest (p : Fin r → Edge h) :
    ∃ F : Finset (Fin r), F.card ≤ h ∧ ∀ i, signed p F (p i).1 (p i).2 := by
  obtain ⟨F,small,works⟩ := small_span p
  exact ⟨F,small,paths works⟩

end
end MultiplicationBudget.WitnessCodes
