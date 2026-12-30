import KSFinalMsStrict

namespace KSFinal
noncomputable section
namespace Mass



theorem concrete_witness (d : ℕ) (u : Fin d→ℚ) (hu : ∀ i, u i≠0) (k : Fin d)
    (m : ℕ) : ∃ x : Tensors (Fin d) (d*m+2), x≠0 ∧ fixed u x ∧ balanced m x := by
  induction m with
  | zero =>
    rw [Nat.mul_zero,zero_add]
    exact ⟨inversePair u,inversePair_ne u hu k,inversePair_fixed u hu,inversePair_balanced u⟩
  | succ m ih =>
    obtain ⟨y,hy,hf,hb⟩ := ih
    rw [show d*(m+1)+2=d+(d*m+2) by ring]
    have hc := top_count (Fintype.card_fin d).symm (volume d) (volume_alt d)
    have h := top_fixed u hu (Fintype.card_fin d).symm (volume d) (volume_alt d)
    refine ⟨attach (volume d) y,attach_nonzero _ _ (volume_nonzero d) hy,
      attach_fixed u _ _ h hf,?_⟩
    rw [add_comm m 1]
    exact attach_constant _ _ 1 m hc hb

/-- The first strict transition at rank 21. The universal bound is
    attained. Every minimizer, including every nonzero one, incurs
    precisely 120 units of mass in the deficient output coordinates. -/
theorem first_strict (u : Fin 21→ℚ) (hu : ∀ i, u i*u i=1) (k : Fin 21) :
    (∀ x : Tensors (Fin 21) 65, fixed u x → 180*size x ≤ cost u k x) ∧
    (∃ x : Tensors (Fin 21) 65, x≠0 ∧ fixed u x ∧ cost u k x=180*size x) ∧
    ∀ x : Tensors (Fin 21) 65, x≠0 → fixed u x → cost u k x=180*size x →
      leakage u k 3 x=120*size x ∧
      ∃ p q : Fin 65, p≠q ∧ ∃ t∈fibre p q k, deficient 3 k t ∧ contract u p q x t≠0 := by
  have hc := Fintype.card_fin 21
  have hn : 65=Fintype.card (Fin 21)*3+2*1 := by rw [hc]
  have he : floorTerm (Fintype.card (Fin 21)) 3 1=180 := by norm_num [floorTerm]
  have hu' := units u hu
  have h₀ : 65%2=1 := by decide
  refine ⟨?_,?_,?_⟩
  · intro x h
    rw [← he]
    exact tensor_cost u hu k x h (support u hu' x h h₀) 3 1 (by decide) (by omega) hn
  · obtain ⟨x,hx,hf,hb⟩ := concrete_witness 21 u hu' k 3
    exact ⟨x,hx,hf,(twenty_one hc u hu k x hf hb).1⟩
  intro x hx hf hm
  rw [← he] at hm
  have hb := (optimal_iff u hu k x hf h₀ 3 1 (by decide) (by omega) hn).mp hm
  exact ⟨(twenty_one hc u hu k x hf hb).2,
    forced_output u hu k x hx 3 1 hn hb (by decide) (by omega)⟩

end Mass
end
end KSFinal
