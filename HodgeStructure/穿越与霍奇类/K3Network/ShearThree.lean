import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace KSShear

variable {U : Type}

theorem spare (a b : Fin 3) : ∃ d : Fin 3, d ≠ a ∧ d ≠ b := by
  by_cases h : a ≠ 0 ∧ b ≠ 0
  · exact ⟨0,Ne.symm h.1,Ne.symm h.2⟩
  by_cases k : a ≠ 1 ∧ b ≠ 1
  · exact ⟨1,Ne.symm k.1,Ne.symm k.2⟩
  exact ⟨2,by omega,by omega⟩

theorem paint (s : Finset U) (f : U ≃ U) (n : ∀ v, v ≠ f v) :
    ∃ c : U → Fin 3, ∀ v ∈ s, f v ∈ s → c v ≠ c (f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert a s h ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨d,hp,hq⟩ := spare (b (f a)) (b (f.symm a))
    refine ⟨Function.update b a d, ?_⟩
    intro v hv hw
    rw [Finset.mem_insert] at hv hw
    rcases eq_or_ne v a with h₁|h₁
    · subst v
      simp [Ne.symm (n a),hp]
    · rcases eq_or_ne (f v) a with h₂|h₂
      · have e : f.symm a = v := by simp [← h₂]
        rw [e] at hq
        rw [Function.update_of_ne h₁,h₂,Function.update_self]
        exact Ne.symm hq
      · rw [Function.update_of_ne h₁,Function.update_of_ne h₂]
        exact hb v (hv.resolve_left h₁) (hw.resolve_left h₂)

theorem three [Fintype U] (f : U ≃ U) (n : ∀ v, v ≠ f v) :
    ∃ c : U → Fin 3, ∀ v, c v ≠ c (f v) := by
  obtain ⟨c,h⟩ := paint Finset.univ f n
  exact ⟨c,fun v => h v (Finset.mem_univ _) (Finset.mem_univ _)⟩

end KSShear