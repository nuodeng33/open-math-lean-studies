import KSFinalMsTransition

namespace KSFinal
noncomputable section
namespace Mass



theorem volume_power (d : ℕ) (u : Fin d→ℚ) (hu : ∀ i, u i≠0)
    (m : ℕ) : ∃ x : Tensors (Fin d) (d*(m+1)), x≠0 ∧ fixed u x ∧ balanced (m+1) x := by
  have hc := top_count (Fintype.card_fin d).symm (volume d) (volume_alt d)
  have h := top_fixed u hu (Fintype.card_fin d).symm (volume d) (volume_alt d)
  induction m with
  | zero =>
    rw [zero_add,mul_one]
    exact ⟨volume d,volume_nonzero d,h,fun t ht i => Or.inl (hc t ht i)⟩
  | succ m ih =>
    obtain ⟨y,hy,hf,hb⟩ := ih
    rw [show d*(m+1+1)=d+d*(m+1) by ring]
    refine ⟨attach (volume d) y,attach_nonzero _ _ (volume_nonzero d) hy,
      attach_fixed u _ _ h hf,?_⟩
    rw [add_comm (m+1) 1]
    exact attach_constant _ _ 1 (m+1) hc hb

theorem rank21_both (u : Fin 21→ℚ) (hu : ∀ i, u i*u i=1) (k : Fin 21) :
    (∀ x : Tensors (Fin 21) 63, fixed u x → 126*size x ≤ cost u k x) ∧
    (∃ x : Tensors (Fin 21) 63, x≠0 ∧ fixed u x ∧ cost u k x=126*size x) ∧
    (∀ x : Tensors (Fin 21) 65, fixed u x → 180*size x ≤ cost u k x) ∧
    (∃ x : Tensors (Fin 21) 65, x≠0 ∧ fixed u x ∧ cost u k x=180*size x) ∧
    ∀ x : Tensors (Fin 21) 65, x≠0 → fixed u x → cost u k x=180*size x →
      leakage u k 3 x=120*size x ∧
      ∃ π : Equiv.Perm (Fin 65),
        126*size (first (n:=63) u (relabel π x)) < cost u k (first (n:=63) u (relabel π x)) := by
  have hn : 63=Fintype.card (Fin 21)*3+2*0 := by simp
  have h0 : floorTerm (Fintype.card (Fin 21)) 3 0=126 := by norm_num [floorTerm]
  have hu' := units u hu
  refine ⟨?_,?_,rank21 u hu k⟩
  · intro x hx
    rw [← h0]
    exact tensor_cost u hu k x hx (support u hu' x hx (by decide)) 3 0 (by decide)
      (Nat.zero_le _) hn
  obtain ⟨x,hx,hf,hb⟩ := volume_power 21 u hu' 2
  exact ⟨x,hx,hf,by rw [← h0];exact equal_cost u hu k x hf 3 0 hn hb⟩

end Mass
end
end KSFinal
