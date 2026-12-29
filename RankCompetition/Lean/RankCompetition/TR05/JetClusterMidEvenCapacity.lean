module

public import RankCompetition.TR05.JetClusterMidEvenBound

/-! Bound the total at a shared receiver by separating the two parities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven
open Batches
namespace Model

variable {A q s k : ℕ} (G : Model A q s k)

theorem joint_le (r : Fin A) (v : ℕ → ℕ) :
    G.joint r v ≤ if 3*s+k*s ≤ r.val then 2*((G.p.z+G.p.e)*v 3) else 0 := by
  by_cases h : 0 < G.p.z+G.p.e
  · by_cases hr : 3*s+k*s ≤ r.val
    · rw [ite_eq_left hr,two_mul]
      let w := (G.p.z+G.p.e)*v 3
      have hu (n : ℕ) :
          (∑ i : Fin s, if G.shared i = r ∧ i.val%2=n then w else 0) ≤ w := by
        apply at_most_one
        · intro i j hi hj
          have he := congrArg Fin.val (hi.1.trans hj.1.symm)
          simp only [shared,ite_eq_left h] at he
          omega
        exact fun _ _ => le_rfl
      have h₂ := Nat.add_le_add (hu 0) (hu 1)
      rw [← sum_add_distrib] at h₂
      refine le_trans ?_ h₂
      refine sum_le_sum fun i _ => ?_
      dsimp only [w]
      split_ifs <;> omega
    have hn (i : Fin s) : G.shared i ≠ r := by
      intro hh
      have he := congrArg Fin.val hh
      simp only [shared,ite_eq_left h] at he
      omega
    simp [joint,hn]
  simp [joint,show G.p.z+G.p.e=0 by omega]

def capacity (s k : ℕ) (r : Fin A) (L M : ℕ) :=
  if r.val < s then L else if r.val < 3*s then 0 else if r.val < 3*s+k*s then M else L

theorem capacity_le (r : Fin A) (v : ℕ → ℕ) {L M : ℕ}
    (hd : G.b.a*v 2+G.b.b*v 3 ≤ L)
    (hj : 2*((G.p.z+G.p.e)*v 3) ≤ L)
    (hx : G.p.x*v 2 ≤ M)
    (hp : ∀ j, G.cost j v + G.p.x*v 2 ≤ M) :
    toRow G.batches r (fun z => v z.n) ≤ capacity s k r L M := by
  rw [G.incoming]
  refine le_trans (Nat.add_le_add
    (Nat.add_le_add (G.request_le r v hp) (Nat.add_le_add (G.joint_le r v) (G.direct_le r v)))
    (G.recycled_le r v)) ?_
  unfold zone capacity
  split_ifs <;> omega

theorem inbound (r : Fin A) :
    toRow G.batches r Batch.n ≤ capacity s k r q q ∧
    toRow G.batches r (fun z => (z.n-1)^2) ≤ capacity s k r (q-s) (q-s+2*G.p.x) := by
  have h₀ := G.b.mass
  have h₁ := G.b.pay
  have hs := G.h.room
  have hx := G.p.inside
  obtain ⟨hw,hc⟩ := G.p.extra
  constructor
  · refine G.capacity_le r id (by simp only [id_eq];omega) hw (by simp only [id_eq];omega) ?_
    intro j
    have := (G.p.space j).1
    simp only [id_eq,cost]
    omega
  refine G.capacity_le r (fun t => (t-1)^2) (by norm_num;omega) (by norm_num;omega)
    (by norm_num;omega) ?_
  intro j
  have := (G.p.space j).2
  norm_num [cost]
  omega

end Model

end RankCompetition.TR05.Jet.Cluster.MidEven
