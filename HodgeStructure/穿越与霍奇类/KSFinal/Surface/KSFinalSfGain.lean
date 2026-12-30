import KSFinalSfParent

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

theorem gain_eq (S : Word) (k : Key a) :
    gain S k=|flux k S|+|flux k S-incoming S k|-|incoming S k| := by
  rw [gain,birth,flux_eq,incoming]
  have hh := step S _ _ k.2.isLt
  rw [hh,add_sub_cancel_left]

theorem gain_nonneg (S : Word) (k : Key a) : 0≤gain S k :=
  (growth S _ _ k.2.isLt).1

theorem sum_gain (a : ℕ) (S : Word) :
    ∑ k : Key a, gain S k ≤ reserve a S := by
  rw [reserve,Finset.sum_range_succ, Fintype.sum_sigma]
  apply le_trans _ (le_add_of_nonneg_right (start_nonneg S a))
  rw [← Fin.sum_univ_eq_sum_range (start S) a]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro e _
  exact Fin.sum_univ_eq_sum_range (birth S e.val) _

theorem pair_le {i j : Key a} (hne : i≠j) (f : Value a) (hf : ∀ k, 0≤f k) :
    f i+f j≤∑ k, f k := by
  have he := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i,j}:Finset (Key a))) (fun k _ _ => hf k)
  simpa [hne] using he

theorem paired {S : Word} (hl : ∀ x∈S, live a x) (h : Makes a S) (hn : S.card=4)
    {i j : Key a} (hne : i≠j) (hi : flux i S≠0) (hj : flux j S≠0) :
    |flux i S|=1 ∧ |flux j S|=1 ∧ gain S i+gain S j≤2 ∧
      ∀ k : Key a, k≠i → k≠j → flux k S=0 := by
  obtain ⟨hc,hc'⟩ := four_bound hl h hn
  have hi' := hc' i
  have hj' := hc' j
  have h2 := pair_le hne (fun k => |flux k S|) fun k => abs_nonneg _
  rw [← cost_sum] at h2
  have hi0 := abs_pos.mpr hi
  have hj0 := abs_pos.mpr hj
  have hi1 : |flux i S|=1 := by omega
  have hj1 : |flux j S|=1 := by omega
  refine ⟨hi1,hj1,?_,?_⟩
  · have hh := (pair_le hne (gain S) (gain_nonneg S)).trans (sum_gain a S)
    have ht := telescope a S
    rw [last_width h,add_zero] at ht
    have hd := due_le hl
    omega
  intro k hki hkj
  have he := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({k,i,j}:Finset (Key a))) (fun u _ _ => abs_nonneg (flux u S))
  rw [← cost_sum] at he
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,hki,hkj,hne,or_self,
    not_false_eq_true,Finset.sum_singleton] at he
  apply abs_eq_zero.mp
  have hh := abs_nonneg (flux k S)
  omega

end Surface
end
end KSFinal
