module

public import RankCompetition.NR01.TransferWedgeTriple

/-! Between a pair of adjacent rows and a pair of adjacent
columns a positive entry of the transposed slack requires at
least two labels. Two such row pairs and two such column pairs
together require at least three. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Wedge
open Feedback

variable {n r : ℕ}

def columnMasks (v : Fin r → Fin n → ℝ) (j : Fin n) :=
  univ.filter fun k => v k j ≠ 0 ∨ v k (after j) ≠ 0

def slots (u : Fin n → Fin r → ℝ) (v : Fin r → Fin n → ℝ) (i j : Fin n) :=
  rowMasks u i ∩ columnMasks v j

variable {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}

theorem two_slots (hn : 3 ≤ n)
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    {i j} (h : ¬incident j i) : 2 ≤ (slots u v i j).card := by
  obtain ⟨k,l,hk,hl⟩ := (agreement_iff hn hu hv he i j).mp h
  have ht : k ≠ l := by rintro rfl;unfold left minor at hk; nlinarith
  have hm : k ∈ slots u v i j ∧ l ∈ slots u v i j := by
    have h₁ : 0 < u (before i) k * u i l :=
      lt_of_le_of_lt (mul_nonneg (hu _ _) (hu _ _)) (sub_pos.mp hk)
    have h₂ : 0 < v k j * v l (after j) :=
      lt_of_le_of_lt (mul_nonneg (hv _ _) (hv _ _)) (sub_pos.mp hl)
    have hp := mul_ne_zero_iff.mp h₁.ne'
    have hq := mul_ne_zero_iff.mp h₂.ne'
    simp [slots,rowMasks,columnMasks,hp,hq]
  exact one_lt_card.mpr ⟨k,hm.1,l,hm.2,ht⟩

lemma successor_pairs (hn : 3 ≤ n) {i j : Fin n} (h : i ≠ j) :
    3 ≤ ({i,after i,j,after j} : Finset (Fin n)).card := by
  by_cases hi : after i = j
  · have h₁ : j ≠ after j := by unfold after;split <;> simp only [Ne,Fin.ext_iff] <;> omega
    have h₂ : i ≠ after j := by
      unfold after at hi ⊢
      split at hi <;> split <;> simp only [Ne,Fin.ext_iff] at * <;> omega
    exact two_lt_card.mpr ⟨i,by simp,j,by simp,after j,by simp,h,h₂,h₁⟩
  have h₁ : i ≠ after i := by unfold after;split <;> simp only [Ne,Fin.ext_iff] <;> omega
  exact two_lt_card.mpr ⟨i,by simp,after i,by simp,j,by simp,h₁,h,hi⟩

lemma prev_next (i : Fin n) : after (before i) = i := by
  have ht : (before i).val = (if i.val = 0 then n-1 else i.val-1) := by unfold before;split <;> simp_all
  apply Fin.ext
  unfold after
  split <;> simp only <;> split at ht <;> omega

theorem three_slots (hn : 3 ≤ n)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    {x y z w : Fin n} (hxy : x ≠ y) (hzw : z ≠ w)
    {T : Finset (Fin r)} (h : ∀ i ∈ ({x,y} : Finset _), ∀ j ∈ ({z,w} : Finset _),
      slots u v i j ⊆ T) : 3 ≤ T.card := by
  let R : Finset (Fin n) := {before x,x,before y,y}
  let C : Finset (Fin n) := {z,after z,w,after w}
  have hR : 3 ≤ R.card := by
    have hh : before x ≠ before y := by
      intro e
      exact hxy (by rw [← prev_next x,← prev_next y,e])
    simpa only [R,prev_next] using successor_pairs hn hh
  have hC : 3 ≤ C.card := successor_pairs hn hzw
  apply compressed_three (u := u) (v := v) hn hR hC
  intro i hi j hj
  have hi' : ∃ a ∈ ({x,y} : Finset _), i = before a ∨ i = a := by
    simp only [R,mem_insert,mem_singleton] at hi ⊢
    grind
  have hj' : ∃ b ∈ ({z,w} : Finset _), j = b ∨ j = after b := by
    simp only [C,mem_insert,mem_singleton] at hj ⊢
    grind
  obtain ⟨a,ha,hia⟩ := hi'
  obtain ⟨b,hb,hjb⟩ := hj'
  rw [he]
  symm
  apply sum_subset (subset_univ _)
  intro k _ hk
  by_contra hne
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hne
  apply hk
  apply h a ha b hb
  simp only [slots,rowMasks,columnMasks,mem_inter,mem_filter,mem_univ,true_and]
  grind

end RankCompetition.NR01.Transfer.Wedge
