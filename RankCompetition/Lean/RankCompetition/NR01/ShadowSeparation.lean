module

public import RankCompetition.NR01.OddShadow

/-!
# Sparse linear relations on a fully incident five-dimensional slice

Every nonzero homogeneous relation has at least three positive and three
negative coefficients. Two distinct simplex normalizations therefore need
at least six labels in their union.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

theorem FullFive.avoid (hs : FullFive W b) (hW : NoRay W)
    (S : Finset I) (hS : S.card ≤ 2) {i : I} (hi : i ∉ S) :
    ∃ x : Points W b, S ⊆ active x.val ∧ 0 < x.val i := by
  obtain ⟨x,hx⟩ := hs.cover S hS
  by_cases h : i ∈ active x.val
  · obtain ⟨D,hd⟩ := directions_of_basis hs.simple
    obtain ⟨y,_,_,_,hy,hkeep,_⟩ := hd.pivot hW x h
    refine ⟨y,fun j hj => hkeep j (hx hj) (fun e => hi (e ▸ hj)),?_⟩
    exact (y.property.1.2 i).lt_of_ne fun he => hy (mem_active.mpr he.symm)
  · exact ⟨x,hx,(x.property.1.2 i).lt_of_ne fun he => h (mem_active.mpr he.symm)⟩

def rising (u : I → ℝ) : Finset I := univ.filter fun i => 0 < u i

@[simp] theorem mem_rising {u : I → ℝ} {i : I} : i ∈ rising u ↔ 0 < u i := by
  simp [rising]

theorem FullFive.signed_nonneg (hs : FullFive W b) (hW : NoRay W) (u : I → ℝ)
    (zero : ∀ x : Points W b, weight u x.val = 0)
    (small : (rising u).card ≤ 2) (i : I) : 0 ≤ u i := by
  by_contra! h
  obtain ⟨x,hx,hi⟩ := hs.avoid hW _ small (i := i) (by simp [h.not_gt])
  have hle (j : I) (_ : j ∈ (univ : Finset I)) : u j * x.val j ≤ 0 := by
    by_cases hj : 0 < u j
    · simp [mem_active.mp (hx (mem_rising.mpr hj))]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hj) (x.property.1.2 j)
  have hlt : ∑ j, u j * x.val j < 0 :=
    sum_neg' hle ⟨i,mem_univ _,mul_neg_of_neg_of_pos h hi⟩
  rw [← weight_apply,zero] at hlt
  exact lt_irrefl _ hlt

theorem FullFive.signed_large (hs : FullFive W b) (hW : NoRay W) (u : I → ℝ)
    (zero : ∀ x : Points W b, weight u x.val = 0)
    (hne : u ≠ 0) : 3 ≤ (rising u).card := by
  by_contra! hh
  have hu := hs.signed_nonneg hW u zero (by omega)
  have hn : ∀ x : Points W b, weight (-u) x.val = 0 := by
    intro x
    simpa [weight_apply,neg_mul,sum_neg_distrib] using congrArg Neg.neg (zero x)
  have hempty : rising (-u) = ∅ := by
    ext i
    simp [(hu i).not_gt]
  have hnu := hs.signed_nonneg hW (-u) hn (by simp [hempty])
  apply hne
  funext i
  exact le_antisymm (by simpa using hnu i) (hu i)

theorem FullFive.signed_support (hs : FullFive W b) (hW : NoRay W) (u : I → ℝ)
    (zero : ∀ x : Points W b, weight u x.val = 0)
    (hne : u ≠ 0) (S : Finset I) (hsupp : ∀ i, u i ≠ 0 → i ∈ S) : 6 ≤ S.card := by
  have hp := hs.signed_large hW u zero hne
  have hn : ∀ x : Points W b, weight (-u) x.val = 0 := by
    intro x
    simpa [weight_apply,neg_mul,sum_neg_distrib] using congrArg Neg.neg (zero x)
  have hq := hs.signed_large hW (-u) hn (neg_ne_zero.mpr hne)
  have hd : Disjoint (rising u) (rising (-u)) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    have ha := mem_rising.mp hi
    have hb : u i < 0 := by simpa using hj
    exact ha.not_ge hb.le
  have hsub : rising u ∪ rising (-u) ⊆ S := by
    intro i hi
    apply hsupp
    intro he
    simp [he] at hi
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hd] at hcard
  omega

theorem FullFive.normalization_union (hs : FullFive W b) (hW : NoRay W)
    (u v : I → ℝ) (h : ∀ x : Points W b, weight u x.val = weight v x.val)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hne : rising u ≠ rising v) :
    6 ≤ (rising u ∪ rising v).card := by
  refine hs.signed_support hW (u-v) ?_ ?_ _ ?_
  · intro x
    have he := h x
    simpa [weight_apply,sub_mul,sum_sub_distrib] using sub_eq_zero.mpr he
  · intro he
    exact hne (congrArg rising (sub_eq_zero.mp he))
  · intro i hi
    by_contra hn
    simp only [mem_union,mem_rising,not_or,not_lt] at hn
    exact hi (sub_eq_zero.mpr ((le_antisymm hn.1 (hu i)).trans (le_antisymm hn.2 (hv i)).symm))

end RankCompetition.NR01.Odd.Slice
