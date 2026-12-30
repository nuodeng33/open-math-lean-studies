import KSFinalMsShorten

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def topAlternating (x : Tensors I n) :=
  ∀ p q : Fin n, p≠q → ∀ t : Index I n, x (t ∘ Equiv.swap p q) = -x t

omit [Fintype I] in
theorem used_axes (x : Tensors I n) (h : oddSupport x) (t : Index I n) (hx : x t≠0) :
    Function.Surjective t := by
  intro i
  have hi := h t hx i
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<occurrences t i by omega)
  exact ⟨p,(Finset.mem_filter.mp hp).2⟩

theorem top_injective (x : Tensors I n) (hn : n=Fintype.card I) (h : oddSupport x)
    (t : Index I n) (hx : x t≠0) : Function.Injective t :=
  ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨used_axes x h t hx,by rw [Fintype.card_fin,hn]⟩).injective

omit [Fintype I] [DecidableEq I] in
theorem reset_swap (t : Index I n) (p q : Fin n) (h : p≠q) :
    Function.update (Function.update t q (t p)) p (t q) = t ∘ Equiv.swap p q := by
  funext r
  by_cases hp : r=p
  · subst r;simp
  by_cases hq : r=q
  · subst r;simp [h.symm]
  simp [hp,hq,Equiv.swap_apply_of_ne_of_ne hp hq]

theorem alt_entry (u : I→ℚ) (x : Tensors I n) (h : fixed u x)
    (p q : Fin n) (hp : p≠q) (t : Index I n) (ht : Function.Injective t) :
    x (t ∘ Equiv.swap p q) = -x t := by
  let s := Function.update t q (t p)
  have h1 : s p=t p := Function.update_of_ne hp _ _
  have h2 : s q=t p := Function.update_self _ _ _
  have hn (r) : s r≠t q := by
    by_cases hq : r=q
    · rw [hq,h2];exact fun he => hp (ht he)
    rw [show s r=t r from Function.update_of_ne hq _ _]
    exact fun he => hq (ht he)
  have hz : move (t q) (t p) x s=0 := by
    rw [move_sum,Finset.sum_apply]
    exact Finset.sum_eq_zero fun r _ => by rw [put,ite_eq_right (hn r)]
  have he : move (t p) (t q) x s=0 := by
    rw [h _ _,Pi.smul_apply,hz,smul_zero]
  have hw : Function.update s q (t q)=t := by
    rw [show s=Function.update t q (t p) from rfl,Function.update_idem,Function.update_eq_self]
  rw [move_sum,Finset.sum_apply,← Finset.sum_subset (Finset.subset_univ ({p,q}:Finset (Fin n)))
    (by
      intro r _ hr
      have hr' : r≠q := fun hh => hr (by simp [hh])
      have hr'' : s r≠t p := by
        rw [show s r=t r from Function.update_of_ne hr' _ _]
        exact fun hh => hr (by simp [ht hh])
      rw [put,ite_eq_right hr'']),
    Finset.sum_insert (by simp [hp]),Finset.sum_singleton,put,put,ite_eq_left h1,
    ite_eq_left h2,hw,add_eq_zero_iff_eq_neg] at he
  rw [← reset_swap t p q hp]
  exact he

theorem top_alt (u : I→ℚ) (x : Tensors I n) (h : fixed u x)
    (hn : n=Fintype.card I) (ho : oddSupport x) : topAlternating x := by
  intro p q hp t
  by_cases ht : x t=0
  · rw [ht,neg_zero]
    by_contra hh
    have hi := top_injective x hn ho _ hh
    have hi' : Function.Injective t := by
      intro i j he
      have ht' : (t ∘ Equiv.swap p q) (Equiv.swap p q i) =
          (t ∘ Equiv.swap p q) (Equiv.swap p q j) := by simp [he]
      exact (Equiv.swap p q).injective (hi ht')
    exact hh ((alt_entry u x h p q hp t hi').trans (by rw [ht,neg_zero]))
  exact alt_entry u x h p q hp t (top_injective x hn ho _ ht)

end Mass
end
end KSFinal
