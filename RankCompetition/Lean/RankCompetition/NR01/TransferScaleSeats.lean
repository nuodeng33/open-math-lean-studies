module

public import RankCompetition.NR01.TransferScaleSubset
public import RankCompetition.NR01.Support

/-! Quantitative private-row or private-column certificates
for any triple of labels, without any restrictions on the
coefficients or the rank balance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Incidence
open RankCompetition.NR01.Odd Odd.Gon Fibers

variable {n r : ℕ} {U V : Fin n → Fin r → ℝ} {B : Finset (Fin r)}

def localSupport (U : Fin n → Fin r → ℝ) (B : Finset (Fin r)) (i : Fin n) :=
  B.filter fun l => U i l ≠ 0

def anchors (U V : Fin n → Fin r → ℝ) (B : Finset (Fin r)) :=
  univ.filter fun i => (localSupport U B i).card = 1 ∨ (localSupport V B i).card = 1

lemma avoided (i : Fin n) (hb : B.card = 3) (hz : ∀ l, U i l * V i l = 0)
    (ha : i ∉ anchors U V B) : i ∈ missing U B ∨ i ∈ missing V B := by
  have hd : Disjoint (localSupport U B i) (localSupport V B i) :=
    disjoint_left.mpr fun l hu hv => mul_ne_zero (mem_filter.mp hu).2 (mem_filter.mp hv).2 (hz l)
  have ht := card_le_card (union_subset (filter_subset (fun l => U i l ≠ 0) B)
    (filter_subset (fun l => V i l ≠ 0) B))
  change (localSupport U B i ∪ localSupport V B i).card ≤ _ at ht
  rw [card_union_of_disjoint hd,hb] at ht
  by_contra! h
  have hp (X : Fin n → Fin r → ℝ) (hx : i ∉ missing X B) :
      0 < (localSupport X B i).card := by
    by_contra! h'
    apply hx
    exact mem_filter.mpr ⟨mem_univ _,fun l hl => not_not.mp fun he =>
      h'.not_gt (card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,he⟩⟩)⟩
  have h₁ := hp U h.1
  have h₂ := hp V h.2
  exact ha (mem_filter.mpr ⟨mem_univ _,by omega⟩)

theorem count (hn : 3 ≤ n) (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ j l, 0 ≤ V j l)
    {s : ℝ} (hs : 0 < s) (he : ∀ i j, ∑ l, U i l * V j l = s*slack n i j)
    (hb : B.card = 3) :
    n ≤ (anchors U V B).card + 2*room (r-3) := by
  let _ : NeZero n := ⟨by omega⟩
  let W := fun i : Fin n => U i.rev
  have hh (i j) : ∑ l, W i l*V j l = s*G i j := by rw [show W i = U i.rev from rfl,he,rev_entry]
  have h₁ := room_bound hn (U := W) (fun i => hu i.rev) hv hs hh B
  have h₂ := room_bound hn hv (V := W) (fun i => hu i.rev) hs
    (fun i j => by rw [Odd.Gon.symm,← hh];exact sum_congr rfl fun _ _ => mul_comm _ _) B
  have hz (i l) : U i l*V i l = 0 := by
    have h := he i i
    rw [(zero_iff hn i i).mpr (Or.inl rfl),mul_zero] at h
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => mul_nonneg (hu _ _) (hv _ _))).mp h l (mem_univ _)
  have hm : univ ⊆ anchors U V B ∪ (missing V B ∪ (missing W B).image Fin.rev) := by
    intro i _
    by_cases ha : i ∈ anchors U V B
    · exact mem_union_left _ ha
    apply mem_union_right
    rcases avoided i hb (hz i) ha with h|h
    · exact mem_union_right _ (mem_image.mpr ⟨i.rev,by simpa [missing,W] using h,Fin.rev_rev _⟩)
    exact mem_union_left _ h
  have hc := (card_le_card hm).trans (card_union_le _ _)
  have hd := (card_union_le (missing V B) ((missing W B).image Fin.rev)).trans
    (Nat.add_le_add h₁ (card_image_le.trans h₂))
  rw [card_univ,Fintype.card_fin] at hc
  rw [card_compl,Fintype.card_fin,hb] at hd
  omega

theorem private_nine (hn : 17 ≤ n) (hr : r = 9)
    (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ j l, 0 ≤ V j l)
    {s : ℝ} (hs : 0 < s) (he : ∀ i j, ∑ l, U i l * V j l = s*slack n i j)
    (hb : B.card = 3) : 0 < (anchors U V B).card := by
  have hh := count (by omega) hu hv hs he hb
  subst r
  have ht : room (9-3) ≤ 8 := room_small (by decide) (by decide)
  omega

end RankCompetition.NR01.Transfer.Incidence
