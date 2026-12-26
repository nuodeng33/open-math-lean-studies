module

public import RankCompetition.NR01.ShadowLocalGain

/-!
# A primal and dual increase cannot share a positive term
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

variable {p : Fin r} {U V : Finset (Fin r)}

omit [NeZero n] in
theorem antipodal_slack (h : root i + root j = 0) (h' : root a + root b = 0) :
    slack n a i = slack n b j := by
  have h₁ := Joint.antipodal_sum h b
  have h₂ := opp_sum h' i
  have hh : slack n a i + slack n b i = slack n b i + slack n b j :=
    Complex.ofReal_injective (mul_left_cancel₀ (show half n ≠ 0 from Complex.exp_ne_zero _)
      (h₂.trans h₁.symm))
  linarith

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
  rw [← antipodal_slack hj hb,← he] at hle
  have ht := (mul_le_mul_of_nonneg_right hh.le (F.nonneg i p)).trans_lt
    (mul_lt_mul_of_pos_left hg ((F.row_nonneg a p).trans_lt hh))
  exact ht.not_ge hle

theorem central_conflict (hn : 35 ≤ n) (hs : 2*(d+1) < n)
    (hk : 2*(r+1-d+1) < n) (hd : 2 ≤ d) (hk' : 2 ≤ r+1-d)
    (hg : F.Good i) (hg' : F.dual.Good i) (h : F.Turn i) : False := by
  obtain ⟨U,hu⟩ := h
  obtain ⟨p,hup,hp,_,_⟩ := F.mark hu
  have hpu : p ∈ U := by rw [hup]; simp
  obtain ⟨hgp,hn'⟩ := F.center_free hn hs hd hg hu hp hpu
  have hD : ¬F.dual.Turn i := F.isolated_turn hn ⟨U,hu⟩
  have hD' : F.dual.Turn (i+1) := by
    by_contra he
    exact hn' (F.double_turn (F.dual.switch_center hn hk hk' hg' hD he))
  obtain ⟨V,hv⟩ := hD'
  have hsub := (F.B_left (i+1)).trans (F.mem_block.mp hu.2.2.2)
  rw [hup] at hsub
  have hpb : p ∈ F.B (i+1) := by
    by_contra h'
    have he : F.B (i+1) ⊆ F.A i :=
      fun _ h => (mem_insert.mp (hsub h)).resolve_left (fun e => h' (e ▸ h))
    exact (F.contact.mp he).elim (cyclic_step F.size i).1 (cyclic_step F.size i).2
  have hnv : p ∉ F.dual.A (i+1) := by rw [F.duoff,mem_compl,not_not];exact hpb
  have hpv : p ∈ V := by
    have h0 := hv.2.1
    rw [add_sub_cancel_right] at h0
    apply F.dual.mem_block.mp h0
    rw [F.duoff,mem_compl]
    exact fun e => hp (F.B_left _ e)
  exact F.gain_conflict hgp (F.dual.adjacent_gain hn hk hk' hg' hv hnv hpv) hsub

theorem pair_conflict (hn : 35 ≤ n) (hs : 2*(d+1) < n)
    (hk : 2*(r+1-d+1) < n) (hd : 2 ≤ d) (hk' : 2 ≤ r+1-d)
    (ha : F.Good i) (hb : F.Good (i+1))
    (hc : F.dual.Good i) (he : F.dual.Good (i+1)) : False := by
  have hx : ¬F.Turn i := F.central_conflict hn hs hk hd hk' ha hc
  have hy : ¬F.Turn (i+1) := F.central_conflict hn hs hk hd hk' hb he
  have h := F.switch_center hn hs hd ha hx hy
  have eq : r + 1 - (r + 1 - d) = d := by have := F.dim;omega
  exact F.dual.central_conflict hn hk (by rw [eq]; exact hs)
    hk' (by rw [eq];exact hd) hc (F.dual_good hb) h

end Restricted

end RankCompetition.NR01.Odd.Cubic
