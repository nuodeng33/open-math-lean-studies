import KSFinalOddCasimir

namespace KSFinal
noncomputable section
namespace OddLie


variable {I A : Type*} [Ring A] [Algebra ℚ A]
    (F : Family ℚ I A)


def rest (n k : ℕ) : List ℚ :=
  ((List.range (n+1)).filter (fun t => decide (t%2=0 ∧ t≠k))).map (eigen n)

theorem target_ne (n k : ℕ) (hn : n%2=1) (hk : k%2=0) :
    eigen n k∉rest n k := by
  intro h
  obtain ⟨l,hl,he⟩ := List.mem_map.mp h
  have hm := of_decide_eq_true (List.mem_filter.mp hl).2
  exact hm.2 (separate n l k hn hm.1 hk he)

theorem rest_mem (n k l : ℕ) (hl : l%2=0) (hle : l≤n) (hne : l≠k) :
    eigen n l∈rest n k := by
  exact List.mem_map.mpr ⟨l,List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨hl,hne⟩⟩,rfl⟩

variable [Fintype I]

def cut (k : ℕ) : Module.End ℚ A :=
  (filterValue (eigen (Fintype.card I) k) (rest (Fintype.card I) k))⁻¹ •
    filterRun (casimir F) (rest (Fintype.card I) k)

theorem cut_mem (R : Subalgebra ℚ (Module.End ℚ A)) (hR : casimir F ∈ R)
    (k : ℕ) : cut F k∈R :=
  R.toSubmodule.smul_mem _ (filter_mem R _ hR _)

variable [DecidableEq I]

theorem cut_word (hn : Fintype.card I%2=1) (k : ℕ) (hk : k%2=0)
    (s : Finset I) (hs : s.card%2=0) :
    cut F k (F.word s).val = if s.card=k then (F.word s).val else 0 := by
  rw [cut,LinearMap.smul_apply,filter_eigen _ _ _ _ (casimir_word F s)]
  by_cases h : s.card=k
  · rw [h,ite_eq_left rfl,inv_smul_smul₀ (filter_ne _ _ (target_ne _ _ hn hk))]
  rw [ite_eq_right h,filter_zero _ _ (rest_mem _ _ _ hs (Finset.card_le_univ s) h),
    zero_smul,smul_zero]

def grade (k : ℕ) := wordSpace F fun t => t=k

theorem cut_grade (hn : Fintype.card I%2=1) (k : ℕ) (hk : k%2=0) :
    (even F).map (cut F k) = grade F k := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply words_le
    intro s hs
    rw [Submodule.mem_comap,cut_word F hn k hk s hs]
    split
    · exact in_words F _ (by assumption)
    exact (grade F k).zero_mem
  apply words_le
  intro s hs
  have ha : s.card%2=0 := by omega
  exact ⟨_,in_words F s ha,by rw [cut_word F hn k hk s ha,ite_eq_left hs]⟩

theorem cut_fixes (hn : Fintype.card I%2=1) (k : ℕ) (hk : k%2=0)
    (x : A) (hx : x∈grade F k) : cut F k x=x := by
  have he : grade F k ≤ LinearMap.ker (cut F k-1) := by
    apply words_le
    intro s hs
    rw [LinearMap.mem_ker,LinearMap.sub_apply,one_apply_eq_self,
      cut_word F hn k hk s (by omega),ite_eq_left hs,sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (he hx))

end OddLie
end
end KSFinal
