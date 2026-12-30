import KSFinalReLower

namespace KSFinal
noncomputable section
namespace RamifiedEight
open SpectralMenu StructureCompetition SupportChoice RamifiedJet
open scoped Classical

variable {K : Type} [Field K] {E H c j e i : ℕ}

theorem three_lower (h : Slots 8 H 3 c) : 24 * H ≤ c := by
  obtain ⟨f,hf,a,b,k,l,ha,hb,hk,hl⟩ := pack_four h
  have he : a = b ∨ a = k ∨ a = l ∨ b = k ∨ b = l ∨ k = l := by omega
  rcases he with e | e | e | e | e | e
  · exact (Nat.mul_le_mul_right H (by decide : 24 ≤ Nat.lcm 5 6)).trans (shared hf ha hb e)
  · exact (Nat.mul_le_mul_right H (by decide : 24 ≤ Nat.lcm 5 7)).trans (shared hf ha hk e)
  · exact (Nat.mul_le_mul_right H (by decide : 24 ≤ Nat.lcm 5 8)).trans (shared hf ha hl e)
  · exact (Nat.mul_le_mul_right H (by decide : 24 ≤ Nat.lcm 6 7)).trans (shared hf hb hk e)
  · exact (Nat.mul_le_mul_right H (by decide : 24 ≤ Nat.lcm 6 8)).trans (shared hf hb hl e)
  · exact (Nat.mul_le_mul_right H (by decide : 24 ≤ Nat.lcm 7 8)).trans (shared hf hk hl e)

theorem any_lower (h : Slots 8 H j c) : 8 * H ≤ c := by
  obtain ⟨f,hf,_,_,_,l,_,_,_,hl⟩ := pack_four h
  exact (Nat.mul_le_mul_right H (Nat.le_of_dvd (hf l).1 hl)).trans (hf l).2

theorem peak_lower (h : Slots 8 H j c) : peak j * H ≤ c := by
  unfold peak
  split
  · subst j; exact one_lower h
  split
  · subst j; exact two_lower h
  split
  · subst j; exact three_lower h
  exact any_lower h

def Plan (v : ℕ) (f : Fin j → ℕ) : Prop :=
  (∀ i, 0 < f i ∧ f i ≤ v) ∧ (∀ a : Fin 8, ∃ i, a.val+1 ∣ f i)

theorem from_plan {v : ℕ} {f : Fin j → ℕ} (h : Plan v f)
    (hc : v * H ≤ c) : Slots 8 H j c := by
  refine ⟨f,fun i => ⟨(h.1 i).1,(Nat.mul_le_mul_right H (h.1 i).2).trans hc⟩,?_⟩
  rintro (_ | a) ha hn
  · omega
  exact h.2 ⟨a,hn⟩

end RamifiedEight
end
end KSFinal
