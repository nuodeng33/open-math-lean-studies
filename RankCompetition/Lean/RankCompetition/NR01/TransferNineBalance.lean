module

public import RankCompetition.NR01.TransferNineOrder

/-! Pair coverage forces every nonzero relation to have at
least three positive and at least three negative coefficients.
This restricts the slope order to balanced sign patterns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

variable {W : Submodule ℝ Vector} {b x : Vector} {l : Label} {e : Equiv.Perm Label}

lemma Relation.positive (h : Relation W b l x) (F : FullNine W b) (hn : x ≠ 0) :
    3 ≤ (univ.filter fun i => 0 < x i).card := by
  by_contra! ht
  obtain ⟨v,hv⟩ := F.cover (univ.filter fun i => 0 < x i) (by omega)
  have hu (i : Label) (_ : i ∈ (univ : Finset Label)) : x i*v.val i ≤ 0 := by
    by_cases hi : 0 < x i
    · rw [mem_active.mp (hv (mem_filter.mpr ⟨mem_univ _,hi⟩)),mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (v.property.1.2 i)
  have he := h.atVertex v
  rw [weight_apply] at he
  have hh := (sum_eq_zero_iff_of_nonpos hu).mp he
  apply hn (h.simple (F.simple v) ?_)
  intro i hi
  exact (mul_eq_zero.mp (hh i (mem_univ _))).resolve_right fun he => hi (mem_active.mpr he)

lemma Relation.neg (h : Relation W b l x) : Relation W b l (-x) := by
  have he (z : Vector) : weight (-x) z = -(weight x z) := by simp [weight_apply]
  exact ⟨by simp [h.1],by rw [he,h.2.1,neg_zero],fun z hz => by rw [he,h.2.2 _ hz,neg_zero]⟩

def side (s : Fin 8 → Bool) (i : Fin 8) (p : Bool) :=
  univ.filter fun j => (i < j ∧ s j = p) ∨ (j < i ∧ s j ≠ p)

def Balanced (s : Fin 8 → Bool) := ∀ i p, 3 ≤ (side s i p).card

variable (C : Chart W b l)

def Chart.word (e : Equiv.Perm Label) (i : Fin 8) := decide (0 < C.x (e i.castSucc))

lemma Chart.balanced (F : FullNine W b) (he : e 8 = l)
    (hm : Monotone (fun i : Fin 8 => C.slope (e i.castSucc))) :
    Balanced (C.word e) := by
  intro i p
  let t := C.slope (e i.castSucc)
  let y := C.y+(-t) • C.x
  let a := if p then y else -y
  have hy : Relation W b l y := C.hy.combine C.hx _
  have hn : y ≠ 0 := C.independent _
  have ha : Relation W b l a ∧ a ≠ 0 := by
    cases p
    · exact ⟨hy.neg,neg_ne_zero.mpr hn⟩
    exact ⟨hy,hn⟩
  have hs : (univ.filter fun k => 0 < a k) ⊆ (side (C.word e) i p).image
      (fun j => e j.castSucc) := by
    intro k hk
    have hp := (mem_filter.mp hk).2
    have hk' : e.symm k ≠ 8 := by
      intro h
      have hl : k = l := (e.symm_apply_eq.mp h).trans he
      rw [hl,ha.1.1] at hp
      exact lt_irrefl _ hp
    have hh : (e.symm k).val < 8 := by rw [Ne,Fin.ext_iff] at hk';omega
    let j : Fin 8 := ⟨(e.symm k).val,hh⟩
    have hke : e j.castSucc = k := e.apply_symm_apply k
    refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,hke⟩
    have hid : y k = (C.slope k-t)*C.x k := by
      simp only [y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sub_mul,C.scale]
      ring
    have hx₁ : C.slope k < t → j < i := by
      intro h
      by_contra! hc
      have h' : t ≤ C.slope (e j.castSucc) := hm hc
      rw [hke] at h'
      exact h.not_ge h'
    have hx₂ : t < C.slope k → i < j := by
      intro h
      by_contra! hc
      have h' : C.slope (e j.castSucc) ≤ t := hm hc
      rw [hke] at h'
      exact h.not_ge h'
    unfold Chart.word
    rw [hke]
    cases p
    · change 0 < -y k at hp
      rw [hid,neg_pos] at hp
      rcases mul_neg_iff.mp hp with ⟨h,g⟩|⟨h,g⟩
      · exact .inl ⟨hx₂ (sub_pos.mp h),by simp [g.not_gt]⟩
      exact .inr ⟨hx₁ (sub_neg.mp h),by simp [g]⟩
    change 0 < y k at hp
    rw [hid] at hp
    rcases mul_pos_iff.mp hp with ⟨h,g⟩|⟨h,g⟩
    · exact .inl ⟨hx₂ (sub_pos.mp h),by simp [g]⟩
    exact .inr ⟨hx₁ (sub_neg.mp h),by simp [g.not_gt]⟩
  exact (ha.1.positive F ha.2).trans ((card_le_card hs).trans card_image_le)

end RankCompetition.NR01.Odd.Nine
