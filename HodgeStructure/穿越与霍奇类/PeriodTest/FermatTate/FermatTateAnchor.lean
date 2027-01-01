import FermatTateSign

namespace FermatTate
noncomputable section

theorem sum_sign (x : Fin 6 → ℤ) (h : ∀ k, Sign (x k)) :
    -6 ≤ ∑ k, x k ∧ (∑ k, x k) ≤ 6 ∧ 2 ∣ ∑ k, x k := by
  have h1 : ∀ k, -1 ≤ x k := fun k => by rcases h k with e | e <;> omega
  have h2 : ∀ k, x k ≤ 1 := fun k => by rcases h k with e | e <;> omega
  have a := Finset.sum_le_sum (s := Finset.univ) (fun k _ => h1 k)
  have b := Finset.sum_le_sum (s := Finset.univ) (fun k _ => h2 k)
  have c : 2 ∣ ∑ k, (x k - 1) := by
    apply Finset.dvd_sum
    intro k _
    rcases h k with e | e <;> omega
  rw [Finset.sum_sub_distrib] at c
  norm_num at a b c
  omega

theorem sign_endpoint (x : Fin 6 → ℤ) (h : ∀ k, Sign (x k))
    (hu : 3 ∣ ∑ k, x k) (hv : 4 ∣ (∑ k, x k) - 6) :
    ∀ k, x k = x 0 := by
  intro k
  by_contra hn
  have ab := sum_sign x h
  have h1 : ∀ i, -1 ≤ x i := fun i => by rcases h i with e | e <;> omega
  have h2 : ∀ i, x i ≤ 1 := fun i => by rcases h i with e | e <;> omega
  have lo : (∑ _ : Fin 6, (-1:ℤ)) < ∑ i, x i := by
    apply Finset.sum_lt_sum (fun i _ => h1 i)
    by_cases hz : x 0 = -1
    · exact ⟨k,Finset.mem_univ _,lt_of_le_of_ne (h1 k) (by omega)⟩
    · exact ⟨0,Finset.mem_univ _,lt_of_le_of_ne (h1 0) (by omega)⟩
  have hi : (∑ i, x i) < ∑ _ : Fin 6, (1:ℤ) := by
    apply Finset.sum_lt_sum (fun i _ => h2 i)
    by_cases hz : x 0 = 1
    · exact ⟨k,Finset.mem_univ _,lt_of_le_of_ne (h2 k) (by omega)⟩
    · exact ⟨0,Finset.mem_univ _,lt_of_le_of_ne (h2 0) hz⟩
  norm_num at lo hi
  omega


theorem anchor_signs (t a g : Fin 6 → ℤ)
    (ht : ∀ k, Sign (t k)) (ha : ∀ k, Sign (a k)) (hg : ∀ k, Sign (g k))
    (h5 : 5 ∣ ∑ k, t k) (h4 : 4 ∣ (∑ k, a k) - 6)
    (h3 : 3 ∣ ∑ k, t k * g k)
    (he : ∀ k, t k*a k*g k = t 0*a 0*g 0) :
    (∃ k, g k ≠ 1) ∧ (∀ k, a k = a 0 ∧ t k*g k = t 0*g 0) := by
  have h : (∑ k, t k) = 0 := by have hs := sum_sign t ht; omega
  let d := t 0*a 0*g 0
  have hd : Sign d := ((ht _).mul (ha _)).mul (hg _)
  have hj (k) : t k*g k = d * a k := by
    apply (ha k).cancel
    rw [mul_right_comm]
    exact (he k).symm
  simp_rw [hj,←Finset.mul_sum] at h3
  have hq : 3 ∣ ∑ k, a k := by
    rcases hd with h1 | h1 <;> simpa [h1] using h3
  have hn := sign_endpoint a ha hq h4
  have heq (k) : t k * g k = t 0 * g 0 := by rw [hj,hj,hn]
  refine ⟨?_,fun k => ⟨hn k,heq k⟩⟩
  by_contra! bad
  have hconst : ∀ k, t k = t 0 := fun k => by simpa [bad] using heq k
  have eq : (∑ k, t k) = ∑ _ : Fin 6, t 0 :=
    Finset.sum_congr rfl (fun k _ => hconst k)
  norm_num at eq
  rcases ht 0 with H | H <;> omega


theorem norm_at_anchor {M : Type} [AddCommGroup M] [IsAddTorsionFree M]
    (σ : M →+ M) (hf : Function.Involutive σ)
    (f : ℤ → ℤ → ℤ → M) (t a g : Fin 6 → ℤ)
    (ht : ∀ k, Sign (t k)) (ha : ∀ k, Sign (a k)) (hg : ∀ k, Sign (g k))
    (h5 : 5 ∣ ∑ k, t k) (h4 : 4 ∣ (∑ k, a k) - 6)
    (h3 : 3 ∣ ∑ k, t k * g k)
    (he : ∀ k, t k*a k*g k = t 0*a 0*g 0)
    (hd : (∃ k, g k ≠ 1) → ∀ x y, Sign x → Sign y →
      f x y (-1) + σ (f x y 1) = 0)
    (z : M) (hz : (6:ℕ) • z = ∑ k, (f (a k) (t k*g k) (t k)
        - σ (f (a k) (t k*g k) (t k)))) :
    ∃ w : M, z = w - σ w := by
  obtain ⟨hne,e⟩ := anchor_signs t a g ht ha hg h5 h4 h3 he
  have h := eq_neg_of_add_eq_zero_left (hd hne _ _ (ha 0) ((ht 0).mul (hg 0)))
  let w := f (a 0) (t 0*g 0) 1
  refine ⟨w,IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute
    (n:=6) (by decide) (add_comm _ _) ?_⟩
  rw [hz, show (6:ℕ) • (w - σ w) = ∑ _ : Fin 6, (w - σ w) by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]]
  apply Finset.sum_congr rfl
  intro k _
  rw [(e k).1,(e k).2]
  rcases ht k with H | H
  · rw [H]
  · rw [H,h,map_neg,hf,sub_neg_eq_add,neg_add_eq_sub]

end
end FermatTate
