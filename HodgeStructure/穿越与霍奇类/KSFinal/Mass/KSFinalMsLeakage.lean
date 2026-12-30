import KSFinalMsEquality

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}


/-- The output is stored on the coordinate fibre t p=t q=k.
    Two appearances of k must be subtracted before reading its degrees. -/
def deficient (m : ℕ) (k : I) (t : Index I n) : Prop :=
  ∃ j, occurrences t j < m + if k=j then 2 else 0

open scoped Classical in
def leakagePair (u : I→ℚ) (k : I) (p q : Fin n) (m : ℕ) (x : Tensors I n) :=
  ∑ t∈fibre p q k, if deficient m k t then contract u p q x t ^2 else 0

def leakage (u : I→ℚ) (k : I) (m : ℕ) (x : Tensors I n) :=
  ∑ p, ∑ q, if p=q then 0 else leakagePair u k p q m x

theorem reset_count (p q : Fin n) (h : p≠q) (k i : I) (t : Index I n) (ht : t∈fibre p q k)
    (j : I) :
    occurrences (reset t p q i) j + (if k=j then 2 else 0) =
      occurrences t j + (if i=j then 2 else 0) := by
  obtain ⟨_,hp,hq⟩ := Finset.mem_filter.mp ht
  have ha := occ_update t p k i hp j
  have hb := occ_update (Function.update t p i) q k i
    ((Function.update_of_ne h.symm _ _).trans hq) j
  rw [reset]
  by_cases hi : i=j <;> by_cases hk : k=j <;> simp [delta,hi,hk] at ha hb ⊢ <;> omega

theorem only_low (p q : Fin n) (h : p≠q) (k i : I) (t : Index I n) (ht : t∈fibre p q k)
    (m : ℕ) (x : Tensors I n) (hb : balanced m x) (hx : x (reset t p q i)≠0)
    (j : I) (hj : occurrences t j < m + if k=j then 2 else 0) :
    j=i ∧ occurrences (reset t p q i) i=m := by
  have he := reset_count p q h k i t ht j
  have hh := hb _ hx j
  by_cases hi : i=j
  · subst j
    rw [ite_eq_left rfl] at he
    exact ⟨rfl,by omega⟩
  rw [ite_eq_right hi] at he
  omega

theorem low_deficient (p q : Fin n) (h : p≠q) (k i : I) (t : Index I n) (ht : t∈fibre p q k)
    (m : ℕ) (he : occurrences (reset t p q i) i=m) : deficient m k t := by
  have hh := reset_count p q h k i t ht i
  rw [ite_eq_left rfl] at hh
  exact ⟨i,by omega⟩

open scoped Classical in
theorem leak_row (u : I→ℚ) (hu : ∀ j, u j*u j=1) (p q : Fin n) (h : p≠q) (k : I)
    (t : Index I n) (ht : t∈fibre p q k) (m : ℕ) (x : Tensors I n) (hb : balanced m x) :
    (if deficient m k t then contract u p q x t ^2 else 0) =
     ∑ i, if occurrences (reset t p q i) i=m then x (reset t p q i)^2 else 0 := by
  by_cases hd : deficient m k t
  · rw [ite_eq_left hd]
    obtain ⟨j,hj⟩ := hd
    have hz (i) (hi : i≠j) : x (reset t p q i)=0 := by
      by_contra hn
      exact hi (only_low p q h k i t ht m x hb hn j hj).1.symm
    rw [contract,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
        (by intro i _ hi;rw [hz i hi,mul_zero]),
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by intro i _ hi;simp [hz i hi])]
    by_cases he : x (reset t p q j)=0
    · simp [he]
    rw [ite_eq_left (only_low p q h k j t ht m x hb he j hj).2,mul_pow,pow_two (u j),hu,one_mul]
  rw [ite_eq_right hd]
  symm
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (fun hm => hd (low_deficient p q h k i t ht m hm))

end Mass
end
end KSFinal
