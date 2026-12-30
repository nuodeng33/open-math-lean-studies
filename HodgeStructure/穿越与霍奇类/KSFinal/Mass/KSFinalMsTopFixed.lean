import KSFinalMsRecover

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

omit [DecidableEq I] in
theorem top_word (hn : n=Fintype.card I)
    (x : Tensors I n) (hx : topAlternating x) (t : Index I n) (ht : x t≠0) :
    Function.Bijective t :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨alternate_inj _ hx _ ht,by rw [Fintype.card_fin,hn]⟩

theorem top_count (hn : n=Fintype.card I)
    (x : Tensors I n) (hx : topAlternating x) (t : Index I n) (ht : x t≠0) (i : I) :
    occurrences t i=1 := by
  have he := top_word hn x hx t ht
  obtain ⟨p,hp⟩ := he.surjective i
  apply Finset.card_eq_one.mpr
  refine ⟨p,?_⟩
  ext q
  simp [← hp,he.injective.eq_iff]

theorem top_off (hn : n=Fintype.card I)
    (x : Tensors I n) (hx : topAlternating x) (i j : I) (hi : i≠j) :
    move i j x=0 := by
  funext t
  change move i j x t=0
  by_contra he
  obtain ⟨p,hp,hu⟩ := move_source i j x t he
  let v := Function.update t p j
  have hv := top_word hn x hx _ hu
  obtain ⟨q,hq⟩ := hv.surjective i
  have hne : p≠q := by
    intro h
    rw [← h,Function.update_self] at hq
    exact hi hq.symm
  have ht : t q=i := by rwa [Function.update_of_ne hne.symm] at hq
  have hd (a : Fin n) (ha : a∉({p,q}:Finset (Fin n))) : t a≠i := by
    intro hi'
    have ha' : a≠p := fun he => ha (by simp [he])
    have he' : a=q := hv.injective ((Function.update_of_ne ha' _ _).trans (hi'.trans hq.symm))
    exact ha (by simp [he'])
  have hs : Function.update t q j=v ∘ Equiv.swap p q := by
    funext r
    by_cases h1 : r=p
    · subst r;simp [v,hne,hne.symm,ht,hp]
    by_cases h2 : r=q
    · subst r;simp [v]
    simp [v,Equiv.swap_apply_of_ne_of_ne h1 h2,h1,h2]
  apply he
  rw [move_sum,Finset.sum_apply,← Finset.sum_subset (Finset.subset_univ ({p,q}:Finset (Fin n)))
      (by intro r _ hr;rw [put,ite_eq_right (hd _ hr)]),
      Finset.sum_insert (by simp [hne]),Finset.sum_singleton,put,put,ite_eq_left hp,
      ite_eq_left ht,hs,hx _ _ hne,add_neg_cancel]

theorem top_fixed (u : I→ℚ) (hu : ∀ i, u i≠0) (hn : n=Fintype.card I)
    (x : Tensors I n) (hx : topAlternating x) : fixed u x := by
  intro i j
  by_cases hi : i=j
  · subst j;rw [mul_inv_cancel₀ (hu _),one_smul]
  rw [top_off hn x hx i j hi,top_off hn x hx j i (Ne.symm hi),smul_zero]

def volume (d : ℕ) : Tensors (Fin d) d :=
  fun t => if ht : Function.Bijective t then
    ((Equiv.Perm.sign (Equiv.ofBijective t ht) : ℤˣ).val:ℚ) else 0

theorem volume_alt (d : ℕ) : topAlternating (volume d) := by
  intro p q hp t
  by_cases h : Function.Bijective t
  · have he := h.comp (Equiv.swap p q).bijective
    have hh : Equiv.ofBijective _ he = Equiv.ofBijective _ h * Equiv.swap p q := Equiv.ext fun _ => rfl
    rw [volume,volume,dite_eq_left he,dite_eq_left h,hh,map_mul,Equiv.Perm.sign_swap hp]
    simp
  have he : ¬ Function.Bijective (t ∘ Equiv.swap p q) := by
    intro hh
    apply h
    have h' := hh.comp (Equiv.swap p q).bijective
    simpa [Function.comp_assoc] using h'
  rw [volume,volume,dite_eq_right h,dite_eq_right he,neg_zero]

theorem volume_nonzero (d : ℕ) : volume d≠0 := by
  intro hz
  have he := congrFun hz id
  have hh : Equiv.ofBijective id (Function.bijective_id (α := Fin d))=1 := Equiv.ext fun _ => rfl
  rw [volume,dite_eq_left Function.bijective_id,hh,map_one] at he
  simp at he

end Mass
end
end KSFinal
