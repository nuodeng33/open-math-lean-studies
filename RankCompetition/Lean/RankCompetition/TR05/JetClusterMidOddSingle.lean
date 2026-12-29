module

public import RankCompetition.TR05.JetClusterMidOddRedirect

/-!
Single destinations for the low rows and for the high rows that have
a low receiver available.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidOdd

variable {A q s : ℕ}

def one (k : ℕ) (p : Packet) (i : Fin A) :=
  if i.val=k then p else Packet.empty

theorem one_sum (f : Packet → ℕ) (hf : f Packet.empty = 0) {k : ℕ} (hk : k < A)
    (p : Packet) : (∑ i : Fin A, f (one k p i)) = f p := by
  rw [sum_eq_single_of_mem (⟨k,hk⟩ : Fin A) (mem_univ _)]
  · simp [one]
  intro i _ hi
  have hn : i.val ≠ k := fun h => hi (Fin.ext h)
  simp [one,hn,hf]

def spare (A q s : ℕ) (p : Packet) : Flights A :=
  fun i j =>
    if i.val < A-s then one (redirect (2*s-A) (A-s) i.val) (Packet.pairs ((s-q)/2)) j
    else if i.val < s then one (i.val-(A-s)) p j else Packet.empty

namespace Bounds

variable (H : Bounds A q s) (p : Packet) {i j : Fin A}

include H in
theorem gap (hz : 0 < (s-q)/2) : 2*s-A+2 ≤ A-s := by
  have := H.count
  have := H.pos
  omega

include H in
theorem low_sent (hi : i.val < A-s) :
    sent (spare A q s p) i = 2*((s-q)/2) := by
  simp only [sent,spare,ite_eq_left hi]
  by_cases hz : 0 < (s-q)/2
  · have h := (redirect_ok (H.gap hz) hi).2.1
    rw [one_sum Packet.mass rfl (h.trans_le (Nat.sub_le A s))]
    simp [Packet.pairs,Packet.mass]
  · have hz' : (s-q)/2=0 := by omega
    simp [hz',one,show Packet.pairs 0 = Packet.empty from rfl,
      show Packet.empty.mass=0 from rfl]

theorem send_high (p : Packet) (hi : A-s ≤ i.val) (hi' : i.val < s) :
    sent (spare A q s p) i = p.mass ∧ saved (spare A q s p) i = p.gain := by
  simp only [sent,saved,spare,ite_eq_right (not_lt.mpr hi),ite_eq_left hi']
  have h : i.val-(A-s) < A := by omega
  exact ⟨one_sum _ rfl h _,one_sum _ rfl h _⟩

include H in
theorem direction (hs : 2*s-A ≤ A-s) (hp : 0 < (spare A q s p i j).mass) :
    j.val < A-s ∧ j ≠ i ∧ j ≠ H.rotate i := by
  have := H.pos
  have := H.short
  have ht : i.val < s := by
    by_contra hn
    have hl : ¬ i.val < A-s := by omega
    simp [spare,hl,hn,Packet.empty,Packet.mass] at hp
  have h : j.val < A-s ∧ j.val ≠ i.val := by
    by_cases hi : i.val < A-s
    · simp only [spare,ite_eq_left hi,one] at hp
      split at hp
      · rename_i he
        have hz : 0 < (s-q)/2 := by simp [Packet.mass,Packet.pairs] at hp; omega
        rw [he]
        exact (redirect_ok (H.gap hz) hi).2
      · exact False.elim (Nat.lt_irrefl 0 hp)
    simp only [spare,ite_eq_right hi,ite_eq_left ht,one] at hp
    split at hp
    · omega
    · exact False.elim (Nat.lt_irrefl 0 hp)
  refine ⟨h.1,fun he => h.2 (congrArg Fin.val he),?_⟩
  intro e
  have he := congrArg Fin.val e
  rw [step,ite_eq_left ht] at he
  omega

end Bounds

end RankCompetition.TR05.Jet.Cluster.MidOdd
