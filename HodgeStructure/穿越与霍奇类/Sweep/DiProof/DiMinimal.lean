import DiHalf

/-! No short proper zero-sum in the quotient by the order-two element
forces many subset sums, without an inverse sumset theorem. -/
namespace DiMinimal
open Finset DiFlow DiHalf
variable {d : ℕ} [NeZero (2*d)] {I : Type*}
  {E W : Finset I} {w : I → ZMod (2*d)}

def atom (w : I → ZMod (2*d)) (E : Finset I) : Prop :=
  (∑ i ∈ E, w i) = 0 ∧ ∀ A ⊂ E, A.Nonempty →
    (∑ i ∈ A, w i) ≠ 0 ∧ (∑ i ∈ A, w i) ≠ d

omit [NeZero (2*d)] in
theorem miss (ht : atom w E) (hw : W ⊂ E) (h : (d : ZMod (2*d)) ≠ 0) :
    (d : ZMod (2*d)) ∉ sums w W := by
  intro x
  obtain ⟨s,hs,eh⟩ := memSums.mp x
  by_cases hn : s.Nonempty
  · exact (ht.2 s (lt_of_le_of_lt hs hw) hn).2 eh
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at eh
    exact h eh.symm

theorem small (ht : atom w E) (hw : W ⊂ E) :
    (sums w W).card < 2*d := by
  have h : sums w W ⊂ univ := (ssubset_iff_of_subset (subset_univ _)).mpr
    ⟨d,mem_univ _,miss ht hw halfNe⟩
  simpa only [card_univ,ZMod.card] using card_lt_card h

theorem start (hE : E.Nonempty) (hu : ∀ i ∈ E, IsUnit (w i)) :
    ∃ W ⊆ E, 1 ≤ W.card ∧ 2*W.card ≤ (sums w W).card ∧
      ∀ A ⊆ E, 2*A.card ≤ (sums w A).card → A.card ≤ W.card := by
  classical
  obtain ⟨x,hx⟩ := hE
  let R := E.powerset.filter (fun A => 2*A.card ≤ (sums w A).card)
  have hr : ({x} : Finset I) ∈ R := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),?_⟩
    rw [card_singleton,Nat.mul_one]
    have hne : w x ≠ 0 := by
      intro h
      have hh := halfMul (hu x hx)
      rw [h,mul_zero] at hh
      exact halfNe hh.symm
    apply one_lt_card.mpr
    exact ⟨0,memSums.mpr ⟨∅,empty_subset _,sum_empty⟩,w x,
      memSums.mpr ⟨{x},Subset.rfl,by simp⟩,hne.symm⟩
  obtain ⟨a,ha,hh⟩ := exists_max_image R card ⟨_,hr⟩
  obtain ⟨ha1,ha2⟩ := mem_filter.mp ha
  exact ⟨a,mem_powerset.mp ha1, by simpa using hh _ hr,ha2,
    fun _ h1 h2 => hh _ (mem_filter.mpr ⟨mem_powerset.mpr h1,h2⟩)⟩

theorem many (ht : atom w E) (hu : ∀ i ∈ E, IsUnit (w i))
    (hE : E.Nonempty) (he : E.card ≤ d) :
    2*E.card ≤ (sums w E).card + 1 := by
  classical
  by_contra! bad
  obtain ⟨A,ha,ha0,ha1,ha2⟩ := start hE hu
  have hlt : A ⊂ E := by
    apply ssubset_iff_subset_ne.mpr
    refine ⟨ha,?_⟩
    rintro rfl
    omega
  have hm := miss ht hlt halfNe
  have sm := small ht hlt
  have hstrict : A.card + 1 < E.card := by
    obtain ⟨x,hx,hx'⟩ := (ssubset_iff_of_subset ha).mp hlt
    have h := oneStep (seed w A) (hu x hx)
      (mono w (subset_insert x A)) (shift hx' w) sm
    have h' := card_le_card (mono w (insert_subset hx ha))
    omega
  have hc : 2 ≤ (sums w A).card := by omega
  have prev (i : I) (hi : i ∈ E \ A) :
      ∀ x ∈ sums w A, x ≠ 0 → x - w i ∈ sums w A := by
    obtain ⟨ei,ni⟩ := mem_sdiff.mp hi
    have inc : insert i A ⊆ E := insert_subset ei ha
    have ci := card_insert_of_notMem ni
    apply predecessor (mono w (subset_insert i A))
      (memSums.mpr ⟨∅,empty_subset _,sum_empty⟩) (shift ni w)
    · intro hneg
      obtain ⟨s,hs,hsi⟩ := memSums.mp hneg
      have nis : i ∉ s := fun z => ni (hs z)
      have hsE : insert i s ⊂ E := by
        apply ssubset_iff_subset_ne.mpr
        refine ⟨insert_subset ei (hs.trans ha),?_⟩
        have hh := card_le_card hs
        intro eq
        have heq := congrArg card eq
        rw [card_insert_of_notMem nis] at heq
        omega
      apply (ht.2 _ hsE (insert_nonempty _ _)).1
      rw [sum_insert nis,hsi,add_neg_cancel]
    · by_contra! hhigh
      have h := ha2 _ inc (by omega)
      omega
  obtain ⟨i,hi,hi'⟩ := (ssubset_iff_of_subset ha).mp hlt
  have hcI := mem_sdiff.mpr ⟨hi,hi'⟩
  have hall (j : I) (hj : j ∈ E \ A) : w j = w i :=
    uniqueStep (hu _ hi) (hu _ (mem_sdiff.mp hj).1) (prev _ hcI) (prev _ hj) hc hm
  obtain ⟨k,hk,hk'⟩ := low (x:=∑ j ∈ A, w j) (hu _ hi) (prev _ hcI) hm
    (memSums.mpr ⟨A,Subset.rfl,rfl⟩)
  have htot := sum_sdiff (f:=w) ha
  rw [ht.1,hk',sum_congr rfl hall,sum_const,nsmul_eq_mul,← add_mul,← Nat.cast_add] at htot
  have ht0 := card_sdiff_add_card_eq_card ha
  have ht1 := eqCoord (i:=(E \ A).card + k) (j:=0) (hu _ hi)
    (by omega) (by omega) (by simpa using htot)
  omega

end DiMinimal
