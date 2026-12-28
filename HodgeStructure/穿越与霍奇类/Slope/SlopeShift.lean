import SlopeData

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

variable {d w : Seq} {v r μ : ℝ} {l n : ℕ} {S : Set ℕ}

/-- Moving just to the left of a weight at which the last minimizer
is l. Only the indices larger than l need a common margin. -/
theorem left_margin (w : Seq) {v : ℝ} {l : ℕ} (s : Finset ℕ)
    (hv : 0 < v) (hh : ∀ i ∈ s, l < i → level w v l < level w v i) :
    ∃ r : ℝ, v/2 ≤ r ∧ r < v ∧ ∀ i ∈ s, l < i → level w r l ≤ level w r i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨v/2,le_rfl,by linarith,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a,ha,hav,hp⟩ := ih (fun j hj => hh j (mem_insert_of_mem hj))
    by_cases he : l < i
    · have hgap := hh i (mem_insert_self _ _) he
      have hle : (l:ℝ) < i := Nat.cast_lt.mpr he
      have hx : ((w l:ℝ)-w i)/((i:ℝ)-l) < v := by
        rw [div_lt_iff₀ (sub_pos.mpr hle)]
        unfold level at hgap
        linarith
      let r := max a (((w l:ℝ)-w i)/((i:ℝ)-l))
      have hr : a ≤ r := le_max_left _ _
      refine ⟨r,ha.trans hr,max_lt hav hx,?_⟩
      intro j hj hjl
      rcases mem_insert.mp hj with h|h
      · subst j
        have hb : ((w l:ℝ)-w i)/((i:ℝ)-l) ≤ r := le_max_right _ _
        have hc := (div_le_iff₀ (sub_pos.mpr hle)).mp hb
        unfold level
        linarith
      have hc := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (Nat.cast_le.mpr hjl.le : (l:ℝ) ≤ j))
      have hg := hp j h hjl
      unfold level at *
      linarith
    refine ⟨a,ha,hav,fun j hj hjl => hp j ?_ hjl⟩
    exact (mem_insert.mp hj).resolve_left (fun h => he (h ▸ hjl))

theorem last_min (w : Seq) (hv : 0 < v) (hS : S.Nonempty) :
    ∃ l ∈ S, ∃ r : ℝ, 0 < r ∧ r < v ∧
      (∀ i ∈ S, level w v l ≤ level w v i) ∧
      (∀ i ∈ S, l < i → level w r l ≤ level w r i) := by
  obtain ⟨a,ha⟩ := hS
  obtain ⟨m,hm⟩ := large_mul (by linarith : 0 < v/2) (level w v a)
  let s := (range (m+a+1)).filter (· ∈ S)
  have ha' : a ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩
  obtain ⟨k,hk,hmin⟩ := s.exists_min_image (level w v) ⟨_,ha'⟩
  let U := s.filter fun i => level w v i = level w v k
  have hu : U.Nonempty := ⟨_,mem_filter.mpr ⟨hk,rfl⟩⟩
  let l := U.max' hu
  have hl : l ∈ U := U.max'_mem hu
  obtain ⟨hs,he⟩ := mem_filter.mp hl
  have h' : ∀ i ∈ s, l < i → level w v l < level w v i := by
    intro i hi hli
    rw [he]
    exact lt_of_le_of_ne (hmin i hi) (fun h => hli.not_ge
      (U.le_max' _ (mem_filter.mpr ⟨hi,h.symm⟩)))
  obtain ⟨r,hr,hrv,hm'⟩ := left_margin _ _ hv h'
  have large (i : ℕ) (hi : i ∈ S) (ho : i ∉ s) (b : ℝ) (hb : v/2 ≤ b) (hu' : b ≤ v) :
      level w b l ≤ level w b i := by
    have hmi : m ≤ i := by
      by_contra! hj
      exact ho (mem_filter.mpr ⟨mem_range.mpr (by omega),hi⟩)
    have h1 := mul_le_mul hb (Nat.cast_le.mpr hmi) (Nat.cast_nonneg _) (by linarith : 0 ≤ b)
    have h2 := mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg l)
    have h3 : level w v l ≤ level w v a := he.le.trans (hmin a ha')
    unfold level at *
    linarith [Nat.cast_nonneg (α := ℝ) (w i)]
  refine ⟨l,(mem_filter.mp hs).2,r,by linarith,hrv,?_,?_⟩
  · intro i hi
    by_cases hh : i ∈ s
    · exact he.le.trans (hmin _ hh)
    exact large _ hi hh v (by linarith) le_rfl
  · intro i hi hl'
    by_cases hh : i ∈ s
    · exact hm' i hh hl'
    exact large _ hi hh r hr hrv.le

end PoleSequence
end
