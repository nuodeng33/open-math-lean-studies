import ParityGeneralTies
/-! # Boundary shapes and orientation of a nonempty balanced limit mask -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


def widthShape (L : ℕ) (U : Hidden) (l : ℝ) :=
  U.1 = -hR L*U.2.1 ∧ U.2.2 = l*U.2.1

theorem shape_gate {U : Hidden} {l : ℝ} (h : widthShape L U l) (i : Datum L) :
    g U i = U.2.1*((p i:ℝ)+l*c i-hR L) := by
  unfold g gate x
  rw [h.1,h.2]
  ring

theorem present_signs (hp : Epsilon ε) {U : Hidden} (hb : balanced L ε U)
    (hJ : (live L U).Nonempty) : (posMask L U).Nonempty ∧ (negMask L U).Nonempty := by
  have he := balance_on_mask hb
  have hx : (∑ i ∈ posMask L U, weight ε i*g U i) =
      ∑ i ∈ negMask L U, weight ε i*g U i := by
    apply sub_eq_zero.mp
    simp only [posMask,negMask,sum_filter,←sum_sub_distrib]
    refine (sum_congr rfl ?_).trans he
    intro i _
    rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with h|h
    · simp [label,h,h.not_gt,mul_assoc]
    · simp [label,h,h.not_gt,mul_assoc]
  have hd : ∃ i, i ∈ posMask L U ∨ i ∈ negMask L U := by
    obtain ⟨i,hi⟩ := hJ
    exact ⟨i,(lt_or_gt_of_ne (encoded i).2.2.2.1).imp (fun h => mem_filter.mpr ⟨hi,h⟩)
      (fun h => mem_filter.mpr ⟨hi,h⟩)⟩
  have hh (i : Datum L) (hi : i ∈ live L U) : 0 < weight ε i*g U i :=
    mul_pos (weight_pos hp.1 hp.2 i) (mem_live.mp hi)
  constructor
  · by_contra hn
    obtain ⟨i,hi⟩ := hd
    rcases hi with hi|hi
    · exact hn ⟨i,hi⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,sum_empty] at hx
      exact (sum_pos (fun j hj => hh j (mem_filter.mp hj).1) ⟨i,hi⟩).ne' hx.symm
  · by_contra hn
    obtain ⟨i,hi⟩ := hd
    rcases hi with hi|hi
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,sum_empty] at hx
      exact (sum_pos (fun j hj => hh j (mem_filter.mp hj).1) ⟨i,hi⟩).ne' hx
    · exact hn ⟨i,hi⟩

theorem lambda_pos_price {U : Hidden} {l : ℝ} (hL : 8 ≤ L) (hs : widthShape L U l)
    (hb : 0 < U.2.1) (hP : (posMask L U).Nonempty) : -1/2 < l := by
  obtain ⟨i,hi⟩ := hP
  have hg := mem_live.mp (mem_filter.mp hi).1
  have hpc : (p i:ℝ)+1 ≤ c i := by exact_mod_cast (mem_filter.mp hi).2
  have hc : (c i:ℝ) ≤ 2*hR L := by
    exact_mod_cast (encoded i).2.2.1.trans (half_bounds L).2.1
  rw [shape_gate hs] at hg
  have hh := (mul_pos_iff_of_pos_left hb).mp hg
  by_contra! h
  nlinarith only [hh,hpc,hc,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (c i))]

theorem all_off_unique_tie (hL : 8 ≤ L) {U : Hidden} {l : ℝ} (hs : widthShape L U l)
    (hb : U.2.1 ≠ 0) (hn : ¬ (live L U).Nonempty) :
    ∃ i : Datum L, ∀ j, j ≠ i → g U j < 0 := by
  have hh : ∀ j : Datum L, g U j ≤ 0 := fun j =>
    le_of_not_gt fun h => hn ⟨j,mem_live.mpr h⟩
  have hL' : 0 < L := by omega
  rcases lt_or_gt_of_ne hb with h|h
  · obtain ⟨i,⟨hi,hj⟩,hu⟩ := encoding_bijective (L:=L) 0 1 (Nat.zero_le _) le_rfl (by omega) (by decide)
    refine ⟨i,fun j hj' => lt_of_le_of_ne (hh j) ?_⟩
    intro hz
    have hg := hh i
    rw [shape_gate hs,hi,hj] at hg
    have hl : hR L ≤ l := by
      have hz := nonneg_of_mul_nonpos_right hg h
      norm_num at hz
      linarith only [hz]
    have hp0 : 0 < l := (by exact_mod_cast (show 0 < ceiling L by have := half_width hL;omega) : 0<hR L).trans_le hl
    rw [shape_gate hs] at hz
    have hz := (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hb))
    have he : 1 ≤ (c j:ℝ) := by exact_mod_cast (encoded j).2.1
    have hjj : c j = 1 := by
      by_contra hn
      have h' : 1 < (c j:ℝ) := by exact_mod_cast (lt_of_le_of_ne (encoded j).2.1 (Ne.symm hn))
      linarith only [mul_lt_mul_of_pos_left h' hp0,hz,hl,Nat.cast_nonneg (α:=ℝ) (p j)]
    have hjp : p j = 0 := by
      apply Nat.cast_injective (R:=ℝ)
      rw [hjj] at hz
      simp only [Nat.cast_one,mul_one] at hz
      push_cast
      linarith only [hz,hl,Nat.cast_nonneg (α:=ℝ) (p j)]
    exact hj' (hu j ⟨hjp,hjj⟩)
  · obtain ⟨i,⟨hi,hj⟩,hu⟩ := encoding_bijective (L:=L) L 1 le_rfl le_rfl (by omega) (by omega)
    refine ⟨i,fun j hj' => lt_of_le_of_ne (hh j) ?_⟩
    intro hz
    have hg := hh i
    rw [shape_gate hs,hi,hj] at hg
    have hl : (L:ℝ)+l ≤ hR L := by
      have hz := nonpos_of_mul_nonpos_right hg h
      simp only [Nat.cast_one,mul_one] at hz
      linarith only [hz]
    have hn : l < 0 := by
      have hx : ceiling L < L := by unfold ceiling;omega
      linarith only [hl,show (hR L) < L by exact_mod_cast hx]
    rw [shape_gate hs] at hz
    have hz := (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hb))
    have he : (p j:ℝ) ≤ L := by exact_mod_cast (encoded j).1
    have hjj : c j = 1 := by
      by_contra hn'
      have h' : 1 < (c j:ℝ) := by exact_mod_cast (lt_of_le_of_ne (encoded j).2.1 (Ne.symm hn'))
      linarith only [mul_lt_mul_of_neg_left h' hn,hz,hl,he]
    have hjp : p j = L := by
      apply Nat.cast_injective (R:=ℝ)
      rw [hjj] at hz
      simp only [Nat.cast_one,mul_one] at hz
      linarith only [hz,hl,he]
    exact hj' (hu j ⟨hjp,hjj⟩)

#print axioms all_off_unique_tie
#print axioms present_signs


end MAIS.CoinLine.ParityGeneral
