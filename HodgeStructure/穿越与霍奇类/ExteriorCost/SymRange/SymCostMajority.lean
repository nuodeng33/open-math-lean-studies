import SymCostHyper

namespace SymCost
open Finset

variable {n h R : ℕ} {P A : Point n} {S : Finset (Point n)}

def Elite (h R : ℕ) : Prop := ∀ a ≤ 2*h, room h a ≤ R ∧ (room h a = R → a%2=1)

def winners (A : Point n) (h : ℕ) := (cloud n h).filter fun P => 0 < score (vector A) P

theorem positive_part (A : Point n) (hn : n=2*h) (hp : P ∈ cloud n h) :
    (benefit A P:ℚ) = max (score (vector A) P) 0 := by
  rw [corner_score A hn hp,benefit]
  by_cases h : #A ≤ 2*#(P ∩ A)
  · have h' : (#A:ℚ) ≤ 2*(#(P ∩ A):ℚ) := by exact_mod_cast h
    rw [Nat.cast_mul,Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat,
      max_eq_left (by linarith only [h'])]
  · have h' : 2*(#(P ∩ A):ℚ) < #A := by exact_mod_cast (not_le.mp h)
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),mul_zero,Nat.cast_zero,
      max_eq_right (by linarith only [h'])]

theorem winner_mass (A : Point n) (hn : n=2*h) :
    sweep (winners A h) (vector A) = (room h #A:ℚ) := by
  rw [sweep,winners,sum_filter,← hypergeometric A hn,Nat.cast_sum]
  apply sum_congr rfl
  intro P hp
  rw [positive_part A hn hp]
  split
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith)).symm

theorem no_tie (A : Point n) (hn : n=2*h) (ho : #A%2=1) (hp : P ∈ cloud n h) :
    score (vector A) P ≠ 0 := by
  rw [corner_score A hn hp]
  intro he
  have hx : 2*(#(P ∩ A):ℚ) = #A := by linarith
  have ha : 2*#(P ∩ A)=#A := by exact_mod_cast hx
  omega

theorem half_winners (A : Point n) (hn : n=2*h) (ho : #A%2=1) :
    2*#(winners A h)=n.choose h := by
  let L := (cloud n h).filter fun P => ¬0 < score (vector A) P
  have he : #(winners A h) = #L := by
    refine card_bij' (fun P _ => Pᶜ) (fun P _ => Pᶜ) ?_ ?_
      (fun _ _ => compl_compl _) (fun _ _ => compl_compl _)
    · intro P hp
      obtain ⟨hP,hx⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨cloud_flip hn hP,?_⟩
      rw [score_flip]
      exact not_lt_of_ge (neg_nonpos.mpr hx.le)
    · intro P hp
      obtain ⟨hP,hx⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨cloud_flip hn hP,?_⟩
      rw [score_flip]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hx) (no_tie _ hn ho hP))
  have hh : #(winners A h)+#L=#(cloud n h) := card_filter_add_card_filter_not _
  rw [cloud_size] at hh
  omega

theorem winner_bound (A : Point n) (hn : n=2*h) (hs : S ⊆ cloud n h) :
    sweep S (vector A) ≤ (room h #A:ℚ) ∧
      (sweep S (vector A) = (room h #A:ℚ) → #A%2=1 → S=winners A h) := by
  have hl (P : Point n) (hp : P ∈ cloud n h) :
      (if P ∈ S then score (vector A) P else 0) ≤ (benefit A P:ℚ) := by
    rw [positive_part A hn hp]
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  have eq : ∑ P ∈ cloud n h, (if P ∈ S then score (vector A) P else 0) =
      sweep S (vector A) := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
    rfl
  have ev : (∑ P ∈ cloud n h, (benefit A P:ℚ)) = (room h #A:ℚ) := by
    rw [← Nat.cast_sum,hypergeometric A hn]
  constructor
  · rw [← eq,← ev]
    exact sum_le_sum hl
  · intro he ho
    rw [← eq,← ev] at he
    have hx := (sum_eq_sum_iff_of_le hl).mp he
    ext P
    rw [winners,mem_filter]
    by_cases hp : P ∈ cloud n h
    · have hm := hx P hp
      rw [positive_part A hn hp] at hm
      have hne := no_tie A hn ho hp
      by_cases h : P ∈ S
      · rw [ite_eq_left h] at hm
        exact iff_of_true h ⟨hp,lt_of_le_of_ne (hm.symm ▸ le_max_right _ _) (Ne.symm hne)⟩
      · rw [ite_eq_right h] at hm
        have hu := le_max_left (score (vector A) P) 0
        rw [← hm] at hu
        exact iff_of_false h (fun h => hu.not_gt h.2)
    · exact iff_of_false (fun h => hp (hs h)) (fun h => hp h.1)

theorem sweep_bound (hn : n=2*h) (hc : Elite h R) (hs : S ⊆ cloud n h)
    (x : Vec n) (hx : Bounded x) :
    sweep S x ≤ R ∧ (sweep S x = R → 2*#S=n.choose h) := by
  obtain ⟨A,hA⟩ := to_corner S x hx
  have hA' : #A ≤ 2*h := (card_le_univ A).trans (by rw [Fintype.card_fin,hn])
  obtain ⟨hu,hv⟩ := winner_bound A hn hs
  have hR : (room h #A:ℚ) ≤ R := by exact_mod_cast (hc _ hA').1
  refine ⟨hA.trans (hu.trans hR),?_⟩
  intro e
  have he : (room h #A:ℚ) = R := by linarith
  have ho := (hc _ hA').2 (by exact_mod_cast he)
  rw [hv (by linarith) ho]
  exact half_winners A hn ho

end SymCost
