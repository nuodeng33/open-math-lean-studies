module

public import StructureCompetition.IsolatedGaps.OpenMiss

/-! Two monic pivots with distinct second drops cannot add a common vector. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {B D : Reg} {p q : ℝ[X]} {a n : ℕ}

lemma meet_step (hb : bounded B a) (hd : bounded D a) (ha : a < n-2)
    (hp : p.coeff n = 1) (hq : q.coeff n = 1) (hne : p.coeff (n-2) ≠ q.coeff (n-2)) :
    augment B p ⊓ augment D q = B ⊓ D := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x,hx,r,rfl⟩ := mem_augment.mp hy.1
    obtain ⟨w,hw,s,he⟩ := mem_augment.mp hy.2
    have e (i : ℕ) (hi : a < i) : s*q.coeff i = r*p.coeff i := by
      have h := congrArg (fun z : ℝ[X] => z.coeff i) he
      simpa only [coeff_add,smul_eq_C_mul,coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt ((hb _ hx).trans_lt hi),
        coeff_eq_zero_of_natDegree_lt ((hd _ hw).trans_lt hi),zero_add] using h
    have en := e n (by omega)
    rw [hp,hq,mul_one,mul_one] at en
    have e₂ := e (n-2) ha
    rw [en] at e₂
    have hr : r = 0 := by
      by_contra h
      exact hne (mul_left_cancel₀ h e₂.symm)
    rw [en,hr,zero_smul,zero_smul,add_zero,add_zero] at he
    rw [hr,zero_smul,add_zero]
    exact ⟨hx,he ▸ hw⟩
  exact inf_le_inf le_sup_left le_sup_left

lemma second_log (p : ℝ[X]) (n : ℕ) (hn : 2 ≤ n) :
    p.coeff (n-2) = (logDrops n p).1 := by
  simp only [logDrops,logRows,head_coeff,revAt_le hn]

variable (P : Prefix)

lemma second_H : P.H.coeff (8-2) = P.h6 := by
  rw [second_log _ 8 (by decide),(prefix_drops P).1]

lemma second_T : P.T.coeff (12-2) = P.h6 + P.d := by
  rw [second_log _ 12 (by decide),top_log]

lemma second_twenty : (twenty P).coeff (20-2) = 2*P.h6 + P.d := by
  rw [second_log _ 20 (by decide),twenty_log,top_log,(prefix_drops P).1]
  simp only [Prod.fst_add]
  ring

lemma second_square : (square P).coeff (24-2) = 2*P.h6 + 2*P.d := by
  rw [second_log _ 24 (by decide),square_log,top_log]
  simp only [Prod.fst_add]
  ring

lemma second_fortyFour : (fortyFour P).coeff (44-2) = 4*P.h6 + 3*P.d := by
  rw [second_log _ 44 (by decide),fortyFour_log,square_log,twenty_log,top_log,(prefix_drops P).1]
  simp only [Prod.fst_add]
  ring

end

end StructureCompetition.IsolatedGaps
