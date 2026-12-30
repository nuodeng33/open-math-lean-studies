import UniformSeen
import UniformBatch
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto

namespace StableFill
open Filter
variable {L : ℕ → ℕ → Prop}

def costFit (L : ℕ → ℕ → Prop) (q : ℕ → ℚ) :=
  ∃ b : ℚ, ∀ n, ∃ r, L n r ∧ q r ≤ b

theorem bounded_iff (h : Decreases L) (ht : Reaches L) (q : ℕ → ℚ) :
    costFit L q ↔ (∃ r, Permanent L r) ∨ (∃ b, Often (fun r => q r ≤ b)) := by
  unfold costFit
  constructor
  · rintro ⟨b,hb⟩
    rcases (split (L:=L) h ht (fun r => q r ≤ b)).mp hb with ⟨r,hr,_⟩|ho
    · exact Or.inl ⟨r,hr⟩
    · exact Or.inr ⟨b,ho⟩
  · rintro (⟨r,hr⟩|⟨b,hb⟩)
    · exact ⟨q r,fun n => ⟨r,hr n,le_rfl⟩⟩
    · exact ⟨b,(split (L:=L) h ht (fun r => q r ≤ b)).mpr (Or.inr hb)⟩

theorem grow_test (h : Decreases L) (ht : Reaches L) (q : ℕ → ℚ) :
    costFit L q ↔ (∃ r, Permanent L r) ∨ ¬ Tendsto q atTop atTop := by
  rw [bounded_iff (L:=L) h ht]
  have hp : Tendsto q atTop atTop ↔ ∀ b, ∃ m, ∀ i, m ≤ i → b < q i := by
    rw [tendsto_atTop]
    constructor
    · intro hv b
      obtain ⟨m,hm⟩ := eventually_atTop.1 (hv (b+1))
      exact ⟨m,fun i hi => by have := hm i hi; linarith⟩
    · intro hv b
      obtain ⟨m,hm⟩ := hv b
      exact eventually_atTop.2 ⟨m,fun i hi => (hm i hi).le⟩
  rw [hp]
  unfold Often
  push Not
  rfl

end StableFill
