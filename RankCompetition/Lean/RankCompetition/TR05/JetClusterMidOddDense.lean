module

public import RankCompetition.TR05.JetClusterMidOddInterval
public import RankCompetition.TR05.JetClusterMidOddBuild

/-!
The dense case of the first odd edge. Divide only the packets of the
high sources after the first two intervals.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidOdd

variable {A q s : ℕ}

variable {k : ℕ} {p : Packet}

private theorem cost_zero {a : Packet} (h : a.mass=0) : a.cost=0 := by
  unfold Packet.mass at h
  unfold Packet.cost
  omega

theorem spread_bound (H : Bounds A q s) (h : 2*A < 3*s)
    (hp : p.Good A q s) (E : Enough A q s p k) (j : Fin A) :
    received (spread A s k p) j ≤ 2*q+1-size q s j ∧
    (j.val < A-s → bill (spread A s k p) j ≤ q+(A-s)) ∧
    (A-s ≤ j.val → bill (spread A s k p) j+s ≤ q+1) ∧
    (2*(A-s) ≤ j.val → bill (spread A s k p) j = 0) := by
  have hq := H.dense h
  have hs := H.short
  have hx := small q s j
  by_cases ht : ∃ i, 0 < (spread A s k p i j).mass
  · obtain ⟨i,hi⟩ := ht
    have hz (t : Fin A) (_ : t ∈ univ) (hne : t ≠ i) :
        (spread A s k p t j).mass=0 :=
      Nat.eq_zero_of_not_pos (fun he => hne (unique he hi))
    rw [received,sum_eq_single_of_mem i (mem_univ i) hz,bill,
      sum_eq_single_of_mem i (mem_univ i) (fun t h' he => cost_zero (hz t h' he))]
    obtain ⟨hl,_,e⟩ := location hi
    have hj := (spread_earlier H E hi).2.2
    rcases e with ⟨hn,he,hw⟩ | ⟨_,he,_,hw⟩
    · have hb : j.val < A-s := by omega
      rw [hw,size,ite_eq_left hb]
      have := hp.full
      have := hp.fits
      omega
    · have hb : A-s ≤ j.val := (Nat.le_add_right ..).trans he
      rw [hw]
      have := E.width (j.val-start A s k i.val)
      have := E.cost (j.val-start A s k i.val)
      omega
  · have hz (i : Fin A) : (spread A s k p i j).mass = 0 :=
      Nat.eq_zero_of_not_pos (fun he => ht ⟨i,he⟩)
    rw [received,sum_eq_zero (fun i _ => hz i),bill,sum_eq_zero (fun i _ => cost_zero (hz i))]
    omega

theorem dense (H : Bounds A q s) (h : 2*A < 3*s)
    (hp : p.Good A q s) (E : Enough A q s p k) : Fits H (spread A s k p) := by
  have hb := spread_bound H h hp E
  constructor
  · intro i j hm
    obtain ⟨h₀,h₁,_⟩ := spread_earlier H E hm
    exact ⟨h₀,h₁⟩
  · intro i
    by_cases hi : A-s ≤ i.val ∧ i.val < s
    · rw [(spread_high H h hp E i hi.1 hi.2).1,size,ite_eq_right (not_lt.mpr hi.1)]
    · simp only [sent,spread,ite_eq_right hi,show Packet.empty.mass=0 from rfl,sum_const_zero]
      exact Nat.zero_le _
  · exact spread_high H h hp E
  · exact fun j => (hb j).1
  · exact fun j => (hb j).2.1
  · intro i hi
    have hl : A-s ≤ (H.rotate i).val := by
      have := H.pos
      rw [H.step,ite_eq_left (by omega)]
      omega
    have := (hb _).2.2.1 hl
    omega
  · exact fun j => (hb j).2.2.2

theorem dense_ready (H : Bounds A q s) (h : 2*A < 3*s) :
    ∃ (T : Type) (_ : Fintype T) (R : Plan (Fin A) T),
      R.Ready (2*q+1) (2*q+A) (A*q+s) := by
  obtain ⟨p,hp⟩ := H.pack
  obtain ⟨k,hk⟩ := H.quota h hp
  exact (dense H h hp hk).build

end RankCompetition.TR05.Jet.Cluster.MidOdd
