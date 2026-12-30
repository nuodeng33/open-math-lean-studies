import TwinParity

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} [DecidableEq I]
  {E : I → I → ℤˣ → Prop}

theorem toggle (hc : Connected E) (f : I → I) (a : I → ℤˣ) {i j : I}
    (hn : i ≠ j) (s : ℤˣ) :
    Travel E (joined f a) (joined f (singleTag i s (singleTag j s a))) := by
  let x := joined f a
  have h : move i j s (move i j 1 x) = joined f (singleTag i s (singleTag j s a)) := by
    funext k
    by_cases hi : k = i
    · subst k; simp [move,tag,hn,hn.symm,singleTag,joined,x]
    by_cases hj : k = j
    · subst k; simp [move,tag,hn.symm,singleTag,joined,x]
    simp [move,hi,hj,singleTag,joined,x]
  rw [← h]
  exact Travel.comp (connected_moves hc hn 1 _) (connected_moves hc hn s _)

theorem correct_except (hc : Connected E) (f : I → I) (a b : I → ℤˣ) (j : I) (s : Finset I)
    (hj : j ∉ s) :
    ∃ d : I → ℤˣ, Travel E (joined f a) (joined f d) ∧ ∀ i ∈ s, d i = b i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨a,Travel.stay _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨hj',hj''⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
    obtain ⟨d,hd,he⟩ := ih hj''
    let t := b i * d i
    refine ⟨_,Travel.comp hd (toggle hc f d (Ne.symm hj') t),?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with h | h
    · subst k
      simp [singleTag,Ne.symm hj',t,mul_assoc,Int.units_mul_self]
    · have hki : k ≠ i := fun e => hi (e ▸ h)
      have hkj : k ≠ j := fun e => hj'' (e ▸ h)
      simp [singleTag,hki,hkj,he k h]

variable [Fintype I]

theorem recover_last {d b : I → ℤˣ} (j : I) (hp : ∏ i, d i = ∏ i, b i)
    (h : ∀ k ∈ univ.erase j, d k = b k) : d = b := by
  have hu := prod_congr (s₁ := univ.erase j) rfl h
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase univ b (mem_univ j),hu] at hp
  funext i
  by_cases hi : i = j
  · subst i; exact mul_right_cancel hp
  exact h i (mem_erase.mpr ⟨hi,mem_univ _⟩)

theorem orient (hc : Connected E) (f : I → I) (a b : I → ℤˣ)
    (h : ∏ i, a i = ∏ i, b i) : Travel E (joined f a) (joined f b) := by
  cases isEmpty_or_nonempty I with
  | inl h0 =>
    rw [Subsingleton.elim a b]
    exact Travel.stay _
  | inr h1 =>
    obtain ⟨j⟩ := h1
    obtain ⟨d,hd,he⟩ := correct_except hc f a b j (univ.erase j) (notMem_erase _ _)
    have hp : ∏ i, a i = ∏ i, d i := preserve hc hd
    rwa [recover_last j (hp.symm.trans h) he] at hd

theorem exactly_two (hc : Connected E) {x y : Lifted I}
    (hx : Function.Bijective (first x)) (hy : Function.Bijective (first y)) :
    Travel E x y ↔ ∏ i, signs x i = ∏ i, signs y i := by
  refine ⟨preserve hc,fun h => ?_⟩
  let σ := (Equiv.ofBijective _ hy).trans (Equiv.ofBijective _ hx).symm
  have hp := reorder hc x σ
  have ht := (preserve hc hp).symm.trans h
  have he : first (x ∘ σ) = first y := by
    funext i
    exact (Equiv.ofBijective _ hx).apply_symm_apply (first y i)
  refine Travel.comp hp ?_
  have hu := orient hc (first y) _ _ ht
  have ha : joined (first y) (signs (x ∘ σ)) = x ∘ σ := by rw [← he]; rfl
  rw [ha] at hu
  exact hu

end
end RulingTrace
