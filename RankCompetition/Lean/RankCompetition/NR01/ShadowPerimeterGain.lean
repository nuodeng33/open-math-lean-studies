module

public import RankCompetition.NR01.ShadowPerimeterExit

/-!
# The antipodal contradiction in a regular interval
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Perimeter

variable {r d : ℕ} [NeZero n] (F : Perimeter n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)} {p : Fin r}

def Gain (i : Fin n) (p : Fin r) :=
  ∃ j, root i + root j = 0 ∧ F.H i p < F.H j p

include F in
theorem axial_pair (hne : a ≠ a+1+1+1)
    (h : chordDet (root a) (spin n * root a) (root (a+1+1+1))
      (spin n * root (a+1+1+1)) (root (a+1+1)) (root y) = 0) :
    root (a+1+1) + root y = 0 := by
  have he := equation ((root_inj _).ne hne.symm) h
  have h1 : root a - spin n * root a ≠ 0 := sub_ne_zero.mpr (by
    rw [← step]
    exact (root_inj n).ne (cyclic_step F.size a).1)
  have h2 : 1 - spin n ^ 2 ≠ 0 := by
    intro e
    apply (cyclic_step F.size a).2
    apply root_inj n
    rw [step,step,← mul_assoc,← pow_two,← sub_eq_zero.mp e,one_mul]
  have hz : spin n ≠ 0 := Complex.exp_ne_zero _
  apply (mul_eq_zero.mp (show (spin n * (root a - spin n * root a) * (1 - spin n^2)) *
      (root (a+1+1) + root y) = 0 by
    rw [step (a+1+1),step (a+1),step a] at he
    rw [step,step]
    linear_combination -he)).resolve_left
  exact mul_ne_zero (mul_ne_zero hz h1) h2


theorem local_gain (hn : 35 ≤ n) (g : F.Fixed U t)
    (ha : F.B a ⊆ U.erase t) (hb : F.B (a+1+1+1) ⊆ U.erase t)
    (hp : p ∉ F.A (a+1+1)) (hpu : p ∈ U)
    (hx : a+1+1 ∈ F.block U) (hv : F.ready (a+1+1)) :
    F.Gain (a+1+1) p := by
  obtain ⟨y,h⟩ := F.push_exists g hx hv
  have hne : a ≠ a+1+1+1 := by
    intro e
    have he := Joint.dist_three hn a
    rw [← e,sub_self,Fin.val_zero] at he
    omega
  have ho := F.axial_pair hne (F.push_det g h ha hb).1
  obtain ⟨c,_,hsc⟩ := F.push_scales g h
  have hs := F.transfer_zero g h hsc ha
  have hval := Joint.opposite_value ho a
  refine ⟨y,ho,?_⟩
  have ht : 0 < Real.cos (3*theta n) := by
    have hpi := full_turn (n := n) (by omega)
    have hp' := positive_step (n := n) (by omega)
    have hb : (35:ℝ) ≤ n := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_right hb hp'.le
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hh : 1 < c := by
    by_contra! he
    have hw := mul_le_mul_of_nonneg_right he ((upper n F.size).nonneg a (a+1+1))
    rw [← hs,one_mul] at hw
    rw [next_slack] at hval hw
    linarith
  have hne : p ≠ t := fun e => hp (e.symm ▸ g.fixed _ h.src)
  rw [hsc _ hpu hne]
  exact lt_mul_of_one_lt_left ((F.nonneg _ _).lt_of_ne (fun e => hp (mem_active.mpr e.symm))) hh

theorem front_gain (hn : 35 ≤ n) (hsize : 2*(d+1) < n)
    (hl : F.ready i) (hr : F.ready (i+1)) (hB : F.Band (i-1))
    (ha : F.dual.ready (i-1)) (hi : ¬F.Turn i)
    (hc : F.Center U (i+1)) (hp : p ∉ F.A (i+1)) (hpu : p ∈ U) : F.Gain (i+1) p := by
  obtain ⟨hu,h₁,h₂,h₃⟩ := hc
  rw [add_sub_cancel_right] at h₁
  have ha' : i-1 ∉ F.block U := fun h => hi ⟨U,hu,h,h₁,h₂⟩
  obtain ⟨b,hs⟩ := start_here F.size ha' (by simpa using h₁) (by simpa using h₂)
  generalize he : i-1 = a at hs hB ha
  have hia : i = a+1 := by rw [← he,sub_add_cancel]
  subst i
  have h : F.Clean U (a+1) :=
    ⟨hu,h₁,h₂,(hB _ (by rw [(dist_step F.size a).1];omega)).2,hl,hr⟩
  have hle := F.left_limit hn hsize h hs hB ha hr
  have heq : b = a+1+1+1 := by
    have hneq : b ≠ a+1+1 := fun e => hs.after (e.symm ▸ h₃)
    have ht := hs.len
    have h2 := (dist_step F.size a).2
    have h3 := Joint.dist_three hn a
    by_cases hm : (b-a).val = 2
    · exact (hneq (sub_left_inj.mp (Fin.ext (hm.trans h2.symm)))).elim
    exact sub_left_inj.mp (Fin.ext (by omega : (b-a).val = (a+1+1+1-a).val))
  subst b
  obtain ⟨t,g,hu',hv'⟩ := F.close_pair h hs hB ha
  exact F.local_gain hn g hu' hv' hp hpu h₂ hr

theorem gain_conflict (h : F.Gain i p) (h' : F.dual.Gain a p)
    (ha : F.B a ⊆ insert p (F.A i)) : False := by
  obtain ⟨j,hj,hg⟩ := h
  obtain ⟨b,hb,hh⟩ := h'
  change F.U a p < F.U b p at hh
  have he : F.U a p * F.H i p = slack n a i := by
    rw [← F.prod]
    symm
    apply sum_eq_single_of_mem p (mem_univ _)
    intro s _ hn
    by_cases hs : F.U a s = 0
    · exact mul_eq_zero_of_left hs _
    exact mul_eq_zero_of_right _ (mem_active.mp ((mem_insert.mp
      (ha (F.mem_B.mpr hs))).resolve_left hn))
  have hle : F.U b p * F.H j p ≤ slack n b j := by
    rw [← F.prod]
    exact single_le_sum (f := fun s => F.U b s * F.H j s)
      (fun _ _ => mul_nonneg (F.row_nonneg _ _) (F.nonneg _ _)) (mem_univ p)
  rw [← Restricted.antipodal_slack hj hb,← he] at hle
  have ht := (mul_le_mul_of_nonneg_right hh.le (F.nonneg i p)).trans_lt
    (mul_lt_mul_of_pos_left hg ((F.row_nonneg a p).trans_lt hh))
  exact ht.not_ge hle

end Perimeter

end RankCompetition.NR01.Odd.Cubic
