module

public import RankCompetition.TR05.JetClusterMidOddReceipt
public import RankCompetition.TR05.JetClusterMidOddBuild

/-!
When each long packet can be received whole, reserve the remaining
low rows for pairs and check the high rows by their resulting savings.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidOdd

variable {A q s : ℕ}

namespace Bounds

variable (H : Bounds A q s) {p : Packet}

theorem sparse (hs : 2*s-A ≤ A-s) (hp : p.Good A q s) : Fits H (spare A q s p) := by
  constructor
  · intro i j h
    exact (H.direction p hs h).2
  · intro i
    by_cases h : i.val < A-s
    · rw [H.low_sent p h,size,ite_eq_left h]
      have := H.hab
      have := H.short
      omega
    by_cases ht : i.val < s
    · rw [(send_high p (not_lt.mp h) ht).1,hp.full,size,ite_eq_right h]
    · simp [sent,spare,h,ht,Packet.empty,Packet.mass]
  · intro i hl hi
    obtain ⟨hm,hg⟩ := send_high p hl hi
    rw [hm,hg]
    exact ⟨hp.full,hp.covers⟩
  · intro j
    by_cases h : j.val < A-s
    · have := (H.spare_bounds p j hp).1
      rw [size,ite_eq_left h]
      omega
    · rw [(H.spare_empty p j hs (not_lt.mp h)).1]
      exact Nat.zero_le _
  · intro j _
    exact (H.spare_bounds p j hp).2
  · intro i hi
    have hj : A-s ≤ (H.rotate i).val := by
      have := H.pos
      rw [step,ite_eq_left (by omega)]
      omega
    rw [(H.spare_empty p _ hs hj).2,H.low_sent p hi]
    omega
  · intro j hj
    exact (H.spare_empty p j hs (by omega)).2

include H in
theorem sparse_ready (hs : 2*s-A ≤ A-s) :
    ∃ (T : Type) (_ : Fintype T) (R : Plan (Fin A) T),
      R.Ready (2*q+1) (2*q+A) (A*q+s) := by
  obtain ⟨p,hp⟩ := H.pack
  exact (H.sparse hs hp).build

end Bounds

end RankCompetition.TR05.Jet.Cluster.MidOdd
