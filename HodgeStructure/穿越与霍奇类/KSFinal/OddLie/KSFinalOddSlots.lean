import KSFinalOddParity

namespace KSFinal
noncomputable section
namespace OddLie



open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {a : ℕ}

def sites (t : Fin a→I) (i : I) := Finset.univ.filter fun p => t p=i

def shifted (t : Fin a→I) (k : I) (R : Finset (Fin a)) : Fin a→I :=
  fun p => if p∈R then k else t p

theorem sites_odd (t : Fin a→I) (ha : a%2=1) :
    ∃ i, (sites t i).card%2=1 := by
  have he : a=∑ i, (sites t i).card := by
    conv_lhs => rw [← Fintype.card_fin a,← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f:=t) (fun _ _ => Finset.mem_univ _)
  by_contra hn
  have hs (S : Finset I) : (∑ i∈S, (sites t i).card)%2=0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have h : (sites t i).card%2≠1 := fun he => hn ⟨i,he⟩
      rw [Finset.sum_insert hi]
      omega
  rw [he,hs] at ha
  contradiction

omit [DecidableEq I] in
theorem missing (t : Fin a→I) (ha : a<Fintype.card I) :
    ∃ k, ∀ p, t p≠k := by
  by_contra hn
  have he : Function.Surjective t := by
    intro k
    by_contra he
    exact hn ⟨k,fun p h => he ⟨p,h⟩⟩
  have h := Fintype.card_le_of_surjective t he
  rw [Fintype.card_fin] at h
  omega

theorem slot_turn (p : Fin a) (i k : I) (h : i≠k)
    (u v : ℚ) (T : ArrayT I ℚ a) (t : Fin a→I) :
    inSlot p (Matrix.single i k v - Matrix.single k i u) T t =
      if t p=i then v*T (Function.update t p k)
      else if t p=k then -u*T (Function.update t p i) else 0 := by
  by_cases hi : t p=i
  · simp [inSlot,Matrix.single_apply,hi,h.symm]
  by_cases hk : t p=k
  · simp [inSlot,Matrix.single_apply,hk,h,h.symm]
  simp [inSlot,hi,hk,Ne.symm hi,Ne.symm hk]

omit [Fintype I] [DecidableEq I] in
theorem set_shift (t : Fin a→I) (k : I) (R : Finset (Fin a)) (p : Fin a) :
    Function.update (shifted t k R) p k=shifted t k (insert p R) := by
  funext j
  by_cases h : j=p
  · subst j;simp [shifted]
  simp [shifted,h]

omit [Fintype I] [DecidableEq I] in
theorem clear_shift (t : Fin a→I) (k : I) (R : Finset (Fin a)) (p : Fin a) :
    Function.update (shifted t k R) p (t p)=shifted t k (R.erase p) := by
  funext j
  by_cases h : j=p
  · subst j;simp [shifted]
  simp [shifted,h]

end OddLie
end
end KSFinal
