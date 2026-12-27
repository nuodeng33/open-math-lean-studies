module

public import RankCompetition.NR01.TransferNineRelation

/-! For a vertex using the fixed label, the signs at the
other three labels alternate when they are read in order
of slope. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

variable {W : Submodule ℝ Vector} {b x y : Vector} {l i j k : Label}

def liveSet (v : Points W b) := (active v.val)ᶜ

lemma live {v : Points W b} : i ∈ liveSet v ↔ v.val i ≠ 0 := by
  rw [liveSet,mem_compl,mem_active]

lemma strict {v : Points W b} (hi : i ∈ liveSet v) : 0 < v.val i :=
  (v.property.1.2 i).lt_of_ne (Ne.symm (live.mp hi))

lemma Relation.triple {v : Points W b} (h : Relation W b l x)
    (hs : liveSet v = {l,i,j,k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    x i*v.val i + x j*v.val j + x k*v.val k = 0 := by
  have he : ∑ a ∈ {i,j,k}, x a*v.val a = ∑ a, x a*v.val a := by
    apply sum_subset (subset_univ _)
    intro a _ ha
    by_cases hl : a ∈ liveSet v
    · rw [hs] at hl
      rw [(mem_insert.mp hl).resolve_right ha,h.1,zero_mul]
    rw [live,not_not] at hl
    rw [hl,mul_zero]
  have hz := h.atVertex v
  rw [weight_apply,← he,sum_insert (by simp [hij,hik]),sum_pair hjk,← add_assoc] at hz
  exact hz

lemma Chart.pattern (C : Chart W b l) {v : Points W b} (hv : BasisSet W (active v.val))
    (hs : liveSet v = {l,i,j,k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : C.slope i ≤ C.slope j) (hb : C.slope j ≤ C.slope k) :
    (0 < C.x i ∧ C.x j < 0 ∧ 0 < C.x k) ∨ (C.x i < 0 ∧ 0 < C.x j ∧ C.x k < 0) := by
  have hi := strict (v := v) (i := i) (by rw [hs];simp)
  have hj := strict (v := v) (i := j) (by rw [hs];simp)
  have hk := strict (v := v) (i := k) (by rw [hs];simp)
  have hx := C.hx.triple hs hij hik hjk
  have hy := C.hy.triple hs hij hik hjk
  rw [← C.scale i,← C.scale j,← C.scale k] at hy
  let t := C.slope j
  have he : C.x i*v.val i*(t-C.slope i) = C.x k*v.val k*(C.slope k-t) := by
    unfold t
    linear_combination C.slope j*hx - hy
  have hh : C.x i*v.val i*(t-C.slope i) ≠ 0 := by
    intro h
    have h' := he.symm.trans h
    apply C.independent (-t)
    apply (C.hy.combine C.hx _).simple hv
    intro a ha
    have hu : a ∈ liveSet v := mem_compl.mpr ha
    rw [hs] at hu
    simp only [mem_insert,mem_singleton] at hu
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases hu with rfl|rfl|rfl|rfl
    · rw [C.hx.1,C.hy.1];ring
    · apply mul_right_cancel₀ hi.ne'
      rw [← C.scale]
      linear_combination -h
    · rw [← C.scale]
      unfold t
      ring
    apply mul_right_cancel₀ hk.ne'
    rw [← C.scale]
    linear_combination h'
  rcases lt_or_gt_of_ne hh with h|h
  · have ha' := neg_of_mul_neg_left h (sub_nonneg.mpr ha)
    have hb' := neg_of_mul_neg_left (he ▸ h) (sub_nonneg.mpr hb)
    exact .inr ⟨neg_of_mul_neg_left ha' hi.le,pos_of_mul_pos_left (by linarith : 0 < C.x j*v.val j) hj.le,
      neg_of_mul_neg_left hb' hk.le⟩
  have ha' := pos_of_mul_pos_left h (sub_nonneg.mpr ha)
  have hb' := pos_of_mul_pos_left (he ▸ h) (sub_nonneg.mpr hb)
  exact .inl ⟨pos_of_mul_pos_left ha' hi.le,neg_of_mul_neg_left (by linarith : C.x j*v.val j < 0) hj.le,
    pos_of_mul_pos_left hb' hk.le⟩

end RankCompetition.NR01.Odd.Nine
