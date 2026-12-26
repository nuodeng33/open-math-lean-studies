module

public import RankCompetition.NR01.ShadowExclusive

/-!
# A local increase at an antipodal vertex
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

namespace Restricted

variable {r d : ℕ} [NeZero n] (F : Restricted n r d) {i j a b x y : Fin n} {s t : Fin r}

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
    (hx : a+1+1 ∈ F.block U) (hv : a+1+1 ∉ F.X) :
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


theorem center_position (hn : 35 ≤ n) (hs : 2*(d+1) < n) (hg : F.Good x)
    (h : F.Clean U x) (hC : F.Center U i) (hp : p ∉ F.A i) (hpu : p ∈ U) :
    F.Gain i p ∧ i+1+1 ∉ F.block U := by
  obtain ⟨a,b,hr⟩ := stretch_exists F.size (lt_of_le_of_lt (F.card_block h.size) (by omega))
    h.first h.second
  obtain ⟨ha,hv⟩ := F.good_start hs hg h hr
  obtain ⟨t,g,hL,hR⟩ := F.close_pair h hr ha
  obtain ⟨_,hi,hc,hj⟩ := hC
  rcases F.local_shapes hn hs hg h hr with ⟨rfl,he⟩|⟨rfl,he⟩
  · rw [he,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl
    · exact (hr.before (by simpa using hi)).elim
    exact (hr.after hj).elim
  have heq : i = a+1+1 := by
    rw [he,mem_insert,mem_insert,mem_singleton] at hc
    rcases hc with rfl|e|rfl
    · exact (hr.before (by simpa using hi)).elim
    · exact e
    exact (hr.after hj).elim
  subst i
  exact ⟨F.local_gain hn g hL hR hp hpu hc hv,hr.after⟩

theorem center_free (hn : 35 ≤ n) (hs : 2*(d+1) < n) (hd : 2 ≤ d)
    (hg : F.Good i) (h : F.Center U i) (hp : p ∉ F.A i) (hpu : p ∈ U) :
    F.Gain i p ∧ ¬ F.Turn (i+1) := by
  obtain ⟨_,hc⟩ := F.good_clean hd hg
  have hC : F.Clean U i := ⟨h.1,h.2.2.1,h.2.2.2,hc.left,hc.right⟩
  obtain ⟨hgp,hgap⟩ := F.center_position hn hs hg hC h hp hpu
  refine ⟨hgp,?_⟩
  rintro ⟨V,hv⟩
  have hi := hv.2.1
  rw [add_sub_cancel_right] at hi
  have he := F.pairs_equal h.1 hv.1 h.2.2.1 hi h.2.2.2 hv.2.2.1
    (cyclic_step F.size i).1.symm
  exact hgap (he.symm ▸ hv.2.2.2)

theorem adjacent_gain (hn : 35 ≤ n) (hs : 2*(d+1) < n) (hd : 2 ≤ d)
    (hg : F.Good i) (h : F.Center U (i+1)) (hp : p ∉ F.A (i+1)) (hpu : p ∈ U) :
    F.Gain (i+1) p := by
  obtain ⟨_,hc⟩ := F.good_clean hd hg
  have hi := h.2.1
  rw [add_sub_cancel_right] at hi
  have hC : F.Clean U i := ⟨h.1,hi,h.2.2.1,hc.left,hc.right⟩
  exact (F.center_position hn hs hg hC h hp hpu).1

theorem switch_center (hn : 35 ≤ n) (hs : 2*(d+1) < n) (hd : 2 ≤ d)
    (hg : F.Good i) (h : ¬F.Turn i) (h' : ¬F.Turn (i+1)) :
    F.dual.Turn i := by
  obtain ⟨U,hc⟩ := F.good_clean hd hg
  obtain ⟨a,b,hr⟩ := stretch_exists F.size (lt_of_le_of_lt (F.card_block hc.size) (by omega))
    hc.first hc.second
  obtain ⟨ha,_⟩ := F.good_start hs hg hc hr
  obtain ⟨t,g,hL,hR⟩ := F.close_pair hc hr ha
  obtain ⟨h1,h2,h3,_⟩ := hr.ends F.size
  have hi := hc.first
  rcases F.local_shapes hn hs hg hc hr with ⟨rfl,he⟩|⟨rfl,he⟩
  · rw [he,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · apply F.center_across hc g _ hR
      rw [add_sub_cancel_right]
      exact hL
    exact (hr.after hc.second).elim
  have ht : F.Turn (a+1+1) :=
    ⟨U,hc.size,by rw [add_sub_cancel_right];exact h1,h2,h3⟩
  rw [he,mem_insert,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact (h' ht).elim
  · exact (h ht).elim
  exact (hr.after hc.second).elim

end Restricted

end RankCompetition.NR01.Odd.Cubic
