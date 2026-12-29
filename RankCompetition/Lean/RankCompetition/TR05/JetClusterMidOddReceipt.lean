module

public import RankCompetition.TR05.JetClusterMidOddSingle

/-!
Compute the arrivals of each type. The high packets and optional pairs
use disjoint intervals of low receivers.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidOdd

variable {A q s : ℕ}

namespace Bounds

variable (H : Bounds A q s) (p : Packet) (j : Fin A)

include H in
theorem receipt (f : Packet → ℕ) (hf : f Packet.empty = 0) :
    (∑ i, f (spare A q s p i j)) =
      (recipients A (2*s-A) (A-s) j.val).card * f (Packet.pairs ((s-q)/2)) +
        if j.val < 2*s-A then f p else 0 := by
  have := H.pos
  have := H.short
  let h := 2*s-A
  let l := A-s
  have he (i : Fin A) :
      f (spare A q s p i j) =
        (if i.val < l ∧ redirect h l i.val = j.val then f (Packet.pairs ((s-q)/2)) else 0) +
        (if j.val < h ∧ i.val = l+j.val then f p else 0) := by
    unfold h l
    simp only [spare,one]
    split_ifs <;> omega
  rw [sum_congr rfl (fun i _ => he i),sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
  congr 1
  by_cases hj : j.val < h
  · have hk : l+j.val < A := by unfold l h at *; omega
    rw [ite_eq_left hj,sum_eq_single_of_mem (⟨l+j.val,hk⟩ : Fin A) (mem_univ _)]
    · exact ite_eq_left ⟨hj,rfl⟩
    · intro i _ hi
      exact ite_eq_right (fun he' => hi (Fin.ext he'.2))
  · rw [ite_eq_right hj]
    exact sum_eq_zero (fun _ _ => ite_eq_right (fun e => hj e.1))

theorem no_pairs (j : Fin A) (hj : j.val < 2*s-A) :
    recipients A (2*s-A) (A-s) j.val = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := (mem_filter.mp hi).2.2
  unfold redirect at h
  split_ifs at h <;> omega

include H in
theorem spare_bounds (hp : p.Good A q s) :
    received (spare A q s p) j ≤ q+1 ∧ bill (spare A q s p) j ≤ q+(A-s) := by
  rw [received,bill,H.receipt p j _ rfl,H.receipt p j _ rfl]
  by_cases hj : j.val < 2*s-A
  · rw [no_pairs j hj,card_empty,zero_mul,zero_mul,zero_add,zero_add,
      ite_eq_left hj,ite_eq_left hj]
    exact ⟨hp.full.le,hp.fits⟩
  · simp only [ite_eq_right hj,add_zero]
    have hm : (Packet.pairs ((s-q)/2)).mass = 2*((s-q)/2) := by
      simp [Packet.pairs,Packet.mass]
    have hc : (Packet.pairs ((s-q)/2)).cost ≤ (Packet.pairs ((s-q)/2)).mass := by
      simp [Packet.pairs,Packet.mass,Packet.cost]
      omega
    have hx := Nat.mul_le_mul_left (recipients A (2*s-A) (A-s) j.val).card hc
    rw [hm] at hx ⊢
    have := H.overflow j.val
    omega

include H in
theorem spare_empty (hs : 2*s-A ≤ A-s) (hj : A-s ≤ j.val) :
    received (spare A q s p) j = 0 ∧ bill (spare A q s p) j = 0 := by
  have he (i : Fin A) : (spare A q s p i j).mass = 0 := by
    by_contra! h
    exact (H.direction p hs (Nat.pos_of_ne_zero h)).1.not_ge hj
  refine ⟨sum_eq_zero fun i _ => he i,sum_eq_zero fun i _ => ?_⟩
  have h := he i
  unfold Packet.mass at h
  unfold Packet.cost
  omega

end Bounds

end RankCompetition.TR05.Jet.Cluster.MidOdd
