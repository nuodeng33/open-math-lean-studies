module

public import RankCompetition.TR05.JetClusterMidOddPack

/-!
Split a packet into balanced numbers of pairs and triples. Two or five
receiving rows suffice whenever the low rows are all occupied.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidOdd

variable {A q s : ℕ}

def share (u k j : ℕ) := u/k + if j<u%k then 1 else 0

def part (p : Packet) (k j : ℕ) : Packet :=
  ⟨share p.two k j,share p.three k j,0⟩

variable {k : ℕ}

theorem share_total (u : ℕ) (hk : 0 < k) :
    (∑ j : Fin k, share u k j.val) = u := by
  let e : {j : Fin k // j.val < u%k} ≃ Fin (u%k) :=
    ⟨fun j => ⟨j.val.val,j.property⟩,fun j => ⟨j.castLE (Nat.mod_lt _ hk).le,j.isLt⟩,
      fun _ => rfl,fun _ => rfl⟩
  have he := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_fin] at he
  simp only [share,sum_add_distrib,← sum_filter,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one,he]
  exact Nat.div_add_mod u k

theorem share_bound (u : ℕ) (hk : 0 < k) (j : ℕ) :
    k*share u k j + 1 ≤ u+k := by
  have := Nat.div_add_mod u k
  rw [share,mul_add]
  split <;> simp <;> omega

theorem part_mass (p : Packet) (hp : p.four=0) (hk : 0 < k) :
    (∑ j : Fin k, (part p k j.val).mass) = p.mass := by
  simp only [part,Packet.mass,hp,mul_zero,add_zero,sum_add_distrib,← mul_sum,share_total _ hk]

theorem part_gain (p : Packet) (hp : p.four=0) (hk : 0 < k) :
    (∑ j : Fin k, (part p k j.val).gain) = p.gain := by
  simp only [part,Packet.gain,hp,mul_zero,add_zero,← mul_sum,share_total _ hk]

structure Enough (A q s : ℕ) (p : Packet) (k : ℕ) : Prop where
  pos : 0 < k
  fit : k*(3*s-2*A) ≤ A-s
  width : ∀ j, (part p k j).mass ≤ q
  cost : ∀ j, (part p k j).cost+s ≤ q+1

theorem Bounds.quota (H : Bounds A q s) (h : 2*A < 3*s) {p : Packet}
    (hp : p.Good A q s) : ∃ k, Enough A q s p k := by
  have hq := H.hq
  have hm := H.small
  have hd := H.dense h
  have hw := hp.full
  obtain ⟨h₀,h₁⟩ := hp.small h
  unfold Packet.mass at hw
  by_cases he : 2*q+1 < 3*A
  · have := H.narrow he
    refine ⟨5,by decide,by omega,?_,?_⟩ <;> intro j <;>
      have hx := share_bound p.two (by decide : 0 < 5) j <;>
      have hy := share_bound p.three (by decide : 0 < 5) j
    · simp only [Packet.mass,part]
      omega
    · simp only [Packet.cost,part]
      omega
  · refine ⟨2,by decide,by omega,?_,?_⟩ <;> intro j <;>
      have hx := share_bound p.two (by decide : 0 < 2) j <;>
      have hy := share_bound p.three (by decide : 0 < 2) j
    · simp only [Packet.mass,part]
      omega
    · simp only [Packet.cost,part]
      omega

end RankCompetition.TR05.Jet.Cluster.MidOdd
