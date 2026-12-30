import KSFinalReBridge

namespace KSFinal
noncomputable section
namespace RamifiedEight
open SpectralMenu StructureCompetition SupportChoice RamifiedJet
open scoped Classical

variable {K : Type} [Field K] {E H c j e i : ℕ}

/-- Peak ramification on the whole family of eight covers. -/
def peak (j : ℕ) : ℕ :=
  if j = 1 then 840 else if j = 2 then 35 else if j = 3 then 24 else 8

theorem pack_four (h : Slots 8 H j c) :
    ∃ f : Fin j → ℕ, (∀ i, 0 < f i ∧ f i * H ≤ c) ∧
      ∃ a b k l : Fin j, 5 ∣ f a ∧ 6 ∣ f b ∧ 7 ∣ f k ∧ 8 ∣ f l := by
  obtain ⟨f,hf,hh⟩ := h
  obtain ⟨a,ha⟩ := hh 5 (by decide) (by decide)
  obtain ⟨b,hb⟩ := hh 6 (by decide) (by decide)
  obtain ⟨k,hk⟩ := hh 7 (by decide) (by decide)
  obtain ⟨l,hl⟩ := hh 8 (by decide) (by decide)
  exact ⟨f,hf,a,b,k,l,ha,hb,hk,hl⟩

theorem shared {f : Fin j → ℕ} (hf : ∀ i, 0 < f i ∧ f i * H ≤ c)
    {a b : Fin j} {x y : ℕ} (hx : x ∣ f a) (hy : y ∣ f b)
    (hab : a = b) : Nat.lcm x y * H ≤ c := by
  subst b
  exact (Nat.mul_le_mul_right H (Nat.le_of_dvd (hf a).1 (Nat.lcm_dvd hx hy))).trans
    (hf a).2

theorem one_lower (h : Slots 8 H 1 c) : 840 * H ≤ c := by
  obtain ⟨f,hf,a,b,k,l,ha,hb,hk,hl⟩ := pack_four h
  rw [Subsingleton.elim b a] at hb
  rw [Subsingleton.elim k a] at hk
  rw [Subsingleton.elim l a] at hl
  have hd : 840 ∣ f a := by
    rw [show 840 = Nat.lcm (Nat.lcm 5 6) (Nat.lcm 7 8) by decide]
    exact Nat.lcm_dvd (Nat.lcm_dvd ha hb) (Nat.lcm_dvd hk hl)
  exact (Nat.mul_le_mul_right H (Nat.le_of_dvd (hf a).1 hd)).trans (hf a).2

theorem two_lower (h : Slots 8 H 2 c) : 35 * H ≤ c := by
  obtain ⟨f,hf,a,_,k,l,ha,_,hk,hl⟩ := pack_four h
  have he : a = k ∨ a = l ∨ k = l := by omega
  rcases he with e | e | e
  · exact (Nat.mul_le_mul_right H (by decide : 35 ≤ Nat.lcm 5 7)).trans (shared hf ha hk e)
  · exact (Nat.mul_le_mul_right H (by decide : 35 ≤ Nat.lcm 5 8)).trans (shared hf ha hl e)
  · exact (Nat.mul_le_mul_right H (by decide : 35 ≤ Nat.lcm 7 8)).trans (shared hf hk hl e)

end RamifiedEight
end
end KSFinal
