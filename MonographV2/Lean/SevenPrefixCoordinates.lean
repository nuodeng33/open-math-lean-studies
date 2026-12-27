import SevenPrefixSupport
import SevenActualShiftSlot
open Set MeasureTheory
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

def descGet : (n:ℕ)→DescPrefix n→ℕ→ℝ
  | 0,_,_ => 0
  | n+1,x,k => if k=n then x.2 else descGet n x.1 k

theorem descGet_measurable (n k:ℕ) : Measurable (fun x:DescPrefix n=>descGet n x k) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun x:DescPrefix n × ℝ=>if k=n then x.2 else descGet n x.1 k)
    by_cases h : k=n
    · simpa [h] using (measurable_snd : Measurable (Prod.snd : DescPrefix n × ℝ→ℝ))
    · simpa only [ite_eq_right h,Function.comp_def] using ih.comp measurable_fst

theorem descGet_bound (n k:ℕ) (x:DescPrefix n) (hx:x∈descPrefixSupport n) : |descGet n x k|≤1 := by
  induction n with
  | zero => norm_num [descGet]
  | succ n ih =>
    change x.1∈descPrefixSupport n ∧ x.2∈Icc (-1:ℝ) 1 at hx
    change |if k=n then x.2 else descGet n x.1 k|≤1
    by_cases h : k=n
    · simp only [h,ite_true]; exact abs_le.mpr hx.2
    · simp only [h,ite_false]; exact ih x.1 hx.1

theorem descGet_extend (n k:ℕ) (x:DescPrefix n×ℝ) (hk:k<n) :
    descGet (n+1) x k=descGet n x.1 k := by simp [descGet,ne_of_lt hk]

/-- The original explicitly ordered list is strictly descending and has
exactly 36 coordinates. -/
theorem sevenSlots_desc : slots.Pairwise (fun a b:ℕ=>b<a) := by decide +kernel
theorem sevenSlots_nodup : slots.Nodup := by decide +kernel
theorem sevenSlots_length : slots.length=36 := by decide +kernel

theorem sevenSlots_idx_mono (a b:ℕ) (ha:a∈slots) (hb:b∈slots) (hab:b<a) :
    slots.idxOf a<slots.idxOf b := by
  have hia := List.idxOf_lt_length_of_mem ha
  have hib := List.idxOf_lt_length_of_mem hb
  have ea := List.getElem_idxOf hia
  have eb := List.getElem_idxOf hib
  by_contra hn
  have hle : slots.idxOf b≤slots.idxOf a := by omega
  rcases eq_or_lt_of_le hle with he|h
  · have he' := getElem_congr_idx (c:=slots) (w:=hib) he
    rw [ea,eb] at he'
    omega
  · have hh := List.pairwise_iff_getElem.mp sevenSlots_desc _ _ hib hia h
    rw [ea,eb] at hh
    omega

def descY (n:ℕ) (x:DescPrefix n) (j:ℕ) : ℝ := descGet n x (slots.idxOf j)

theorem descY_measurable (n j:ℕ) : Measurable (fun x:DescPrefix n=>descY n x j) :=
  descGet_measurable n (slots.idxOf j)

theorem descY_cube (n:ℕ) (x:DescPrefix n) (hx:x∈descPrefixSupport n) : ∀ j, |descY n x j|≤1 := by
  intro j; exact descGet_bound n _ x hx

theorem descY_current (n:ℕ) (x:DescPrefix n×ℝ) (hn:n<slots.length) :
    descY (n+1) x slots[n]=x.2 := by
  unfold descY
  rw [sevenSlots_nodup.idxOf_getElem n hn]
  simp [descGet]

theorem descY_preceding (n:ℕ) (x:DescPrefix n×ℝ) (hn:n<slots.length)
    (j:ℕ) (hj:j∈slots) (hgt:slots[n]<j) :
    descY (n+1) x j=descY n x.1 j := by
  apply descGet_extend
  have h:=sevenSlots_idx_mono j slots[n] hj (List.getElem_mem _) hgt
  simpa only [sevenSlots_nodup.idxOf_getElem n hn] using h

#print axioms descY_cube
#print axioms descY_current
#print axioms descY_preceding
end
end ChapterSixVolume
