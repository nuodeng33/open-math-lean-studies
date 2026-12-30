import KSFinalSnStack

namespace KSFinal
namespace SpinNorm

theorem peak {y : Bag} {d : ℤ} (h : 0 < d) (e : total y = 2*d)
    (p : ∀ k, 0 ≤ y k) :
    (∃ i : Slot, 0 < y i ∧ ∀ k, k ≠ i → y k = 0) ∨
    (∃ i j : Slot, i ≠ j ∧ 0 < y i ∧ 0 < y j ∧ ∀ k, k ≠ i → k ≠ j → y k < d) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  have ip : 0 < y i := by
    by_contra! ha
    have hy : total y ≤ 0 :=
      Finset.sum_nonpos (fun k hk => (hi k hk).trans ha)
    omega
  by_cases one : ∀ k, k ≠ i → y k = 0
  · exact .inl ⟨i, ip, one⟩
  push Not at one
  obtain ⟨l, nl, pl⟩ := one
  have ne : (Finset.univ.erase i).Nonempty := ⟨l, by simp [nl]⟩
  obtain ⟨j, hj, high⟩ := Finset.exists_max_image _ y ne
  have nji : j ≠ i := (Finset.mem_erase.mp hj).1
  have jp : 0 < y j :=
    lt_of_lt_of_le (lt_of_le_of_ne (p l) (Ne.symm pl)) (high l (by simp [nl]))
  right
  refine ⟨i,j, nji.symm, ip, jp, ?_⟩
  intro k ki kj
  have hki := hi k (Finset.mem_univ _)
  have hkj := high k (by simp [ki])
  have low : y i + (y j + y k) ≤ total y := by
    calc
      _ = ∑ a ∈ ({i,j,k} : Finset Slot), y a := by
        simp [nji.symm, ki.symm, kj.symm]
      _ ≤ total y := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun a _ _ => p a)
  omega

theorem tower {d : ℤ} {x y : Bag} {S T : Mask} (r : Rich T)
    (h : Tied d x y) (sx : Supported S x) (sy : Supported T y)
    (i : Slot) (ip : 0 < y i) (alone : ∀ k, k ≠ i → y k = 0) :
    Tight S T x y := by
  have ei : y i = 2*d := by
    rw [← h.2]
    exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun k _ nk => alone k nk)).symm
  have hp : 0 < d := by omega
  have hs : ∀ k, S k := by
    intro k
    apply sx
    rw [h.1]
    by_cases u : k = i
    · rw [u]; omega
    · rw [alone k u]; omega
  obtain ⟨j, n, hj⟩ := r i
  have a := (tight_six n.symm hs (sy i ip.ne') hj).times d.toNat
  have hd : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hp.le
  have ex : d.toNat • comp i i = x := by
    funext k
    rw [h.1]
    by_cases u : k = i
    · simp [u, comp, duo, unitAt, hd, ei]; ring
    · simp [u, comp, duo, unitAt, hd, alone k u]
  have ey : d.toNat • duo i i = y := by
    funext k
    by_cases u : k = i
    · simp [u, duo, unitAt, hd, ei]; ring
    · simp [u, duo, unitAt, alone k u]
  rwa [ex,ey] at a

end SpinNorm
end KSFinal
