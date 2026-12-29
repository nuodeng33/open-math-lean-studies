module

public import RankCompetition.TR05.JetClusterMidEvenIncoming

/-! Each private receiver has at most one assigned source of each type. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven
open Batches
namespace Model

variable {A q s k : ℕ} (G : Model A q s k)

theorem at_most_one {E : Type} [Fintype E] {p : E → Prop} [DecidablePred p]
    {v : E → ℕ} {L : ℕ}
    (uniq : ∀ i j, p i → p j → i=j)
    (le : ∀ i, p i → v i ≤ L) :
    (∑ i, if p i then v i else 0) ≤ L := by
  by_cases he : ∃ i, p i
  · obtain ⟨i,hi⟩ := he
    rw [sum_eq_single_of_mem i (mem_univ i),ite_eq_left hi]
    · exact le i hi
    intro j _ hj
    exact ite_eq_right (fun h => hj (uniq j i h hi))
  have hn (i : E) : ¬ p i := fun h => he ⟨i,h⟩
  simp [hn]

def zone (s k : ℕ) (r : Fin A) := 3*s ≤ r.val ∧ r.val < 3*s+k*s

theorem direct_le (r : Fin A) (v : ℕ → ℕ) :
    G.direct r v ≤ if r.val < s then G.b.a*v 2+G.b.b*v 3 else 0 := by
  apply at_most_one
  · intro i j hi hj
    have he := congrArg Fin.val (hi.trans hj.symm)
    exact Fin.ext he
  intro i hi
  rw [← hi,ite_eq_left (show (G.low i).val < s from i.isLt)]

theorem request_le (r : Fin A) (v : ℕ → ℕ) {M : ℕ}
    (hp : ∀ j, G.cost j v + G.p.x*v 2 ≤ M) :
    G.requests r v ≤ if zone s k r then M-G.p.x*v 2 else 0 := by
  apply at_most_one
  · rintro ⟨i,j⟩ ⟨l,n⟩ hi hj
    obtain ⟨rfl,rfl⟩ := G.slot_inj i l j n (hi.trans hj.symm)
    rfl
  rintro ⟨i,j⟩ he
  have hh : zone s k r := he ▸ (show zone s k (G.slot i j) from G.slot_bounds i j)
  rw [ite_eq_left hh]
  exact Nat.le_sub_of_add_le (hp j)

theorem recycled_le (r : Fin A) (v : ℕ → ℕ) :
    G.recycled r v ≤ if zone s k r then G.p.x*v 2 else 0 := by
  have he : G.recycled r v =
      ∑ j : Fin (A-2*s), if G.extra j = r ∧ j.val < k*s then G.p.x*v 2 else 0 := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < k*s <;> simp [push,hj]
  rw [he]
  apply at_most_one
  · intro i j hi hj
    have hu := congrArg Fin.val (hi.1.trans hj.1.symm)
    dsimp only [extra,step] at hu
    split_ifs at hu <;> omega
  intro i hi
  have hh : zone s k r := by
    rw [← hi.1]
    dsimp only [zone,extra,step]
    split <;> omega
  rw [ite_eq_left hh]

end Model

end RankCompetition.TR05.Jet.Cluster.MidEven
