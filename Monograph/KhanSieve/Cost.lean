module

public import KhanSieve.Recorded

/-! Count independent parameters relative to the same field of definition. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

variable {K : Type} [Field K] [CharZero K] {V W : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

def Cost (s : Finset K) (p : K[X]) (n : ℕ) : Prop :=
  ∃ t : Finset K, s ⊆ t ∧ t.card ≤ s.card+n ∧ Over (generated t) p

lemma Cost.bound (h : Cost s p n)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)) :
    r+1 ≤ s.card+n := by
  obtain ⟨t,_,card,coeffs⟩ := h
  exact (param_bound hi fun j => coeffs j.val).trans card

lemma Cost.pair (h : Cost s f n) (g₀ : Cost s g m)
    (op : ∀ t : Finset K, Over (generated t) f → Over (generated t) g →
      Over (generated t) p) : Cost s p (n+m) := by
  classical
  obtain ⟨t,st,ct,ft⟩ := h
  obtain ⟨u,su,cu,gu⟩ := g₀
  have hs : s ⊆ t ∩ u := Finset.subset_inter st su
  have := Finset.card_le_card hs
  have := Finset.card_union_add_card_inter t u
  refine ⟨t ∪ u,st.trans Finset.subset_union_left,by omega,op _ ?_ ?_⟩
  · exact ft.mono (generated_mono Finset.subset_union_left)
  exact gu.mono (generated_mono Finset.subset_union_right)

lemma Cost.mul (h : Cost s f n) (g₀ : Cost s g m) : Cost s (f*g) (n+m) :=
  h.pair g₀ fun _ hf hg => hf.mul hg

lemma Cost.add (h : Cost s f n) (g₀ : Cost s g m) : Cost s (f+g) (n+m) := by
  apply h.pair g₀
  intro t hf hg i
  rw [coeff_add]
  exact (generated t).add_mem (hf i) (hg i)

lemma Cost.mono (h : Cost s f n) (le : n ≤ m) : Cost s f m := by
  obtain ⟨t,st,ct,ft⟩ := h
  exact ⟨t,st,by omega,ft⟩

lemma Cost.zero (s : Finset K) (n : ℕ) : Cost s 0 n :=
  ⟨s,Finset.Subset.refl _,by omega,by intro i;simp⟩

lemma Cost.rows (df : Defined (generated s) V) (piv : Pivots V D) (hp : p ∈ V)
    (A : Finset ℕ) (ok : ∀ i ∈ D, i ≤ p.natDegree →
      i ∈ A ∨ p.coeff i ∈ generated s) : Cost s p A.card := by
  classical
  let t := s ∪ A.image p.coeff
  have st : s ⊆ t := Finset.subset_union_left
  refine ⟨t,st,(Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _),
    (df.mono (generated_mono st)).known piv hp ?_⟩
  intro j hj le
  rcases ok j hj le with ha|hs
  · exact in_generated (Finset.mem_union_right _ (Finset.mem_image_of_mem p.coeff ha))
  exact generated_mono st hs

lemma Cost.full (df : Defined (generated s) V) (piv : Pivots V D) (hp : p ∈ V) :
    Cost s p D.card := Cost.rows df piv hp D fun _ hj _ => .inl hj

end
end MultiplicationBudget.KhanSieve
