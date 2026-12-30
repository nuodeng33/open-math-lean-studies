module

public import LogRank.ChoiceTreeFloor
public import LogRank.ChoiceMix

/-! Combine a three-query selector with any example at the next smaller rectangle loss. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock JointAddress JointSelect
variable {s ℓ j p v : ℕ} {t ε : ℝ}

/-- The first two parameters are log rank bounds. The final parameter
bounds the log loss on each side of the rectangle. -/
def Example (s d c k b : ℕ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : Nonempty A) (_ : Nonempty B)
    (f : A → B → Bool), 2^s ≤ (commMatrix f).rank ∧ (commMatrix f).rank ≤ 2^d ∧
      detCommComplexity f ≤ c ∧ ∀ j ≤ k, Resists f j b

theorem seed (hs : 64 ≤ s) : Example s (4*s) (4*s+4) (2^(s-32)) 4 :=
  ⟨Leaf s,Leaf s,inferInstance,inferInstance,inferInstance,inferInstance,leaf s,
    leaf_floor (by omega),leaf_rank s,leaf_cost s,fun _ => leaf_resists hs⟩

theorem Example.weaken {t' : ℕ} (he : Example s d c k b) (hd : d ≤ r) (hc : c ≤ t')
    (hb : q ≤ b) : Example s r t' k q := by
  obtain ⟨A,B,_,_,_,_,f,hm,hu,hh,hr⟩ := he
  exact ⟨A,B,inferInstance,inferInstance,inferInstance,inferInstance,f,hm,
    hu.trans (Nat.pow_le_pow_right (by decide) hd),hh.trans hc,fun j hj => (hr j hj).mono hb⟩

theorem Example.extend [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} (he : Example s d c k b) (hm : Mixed f (q+8))
    (hq : q+1 ≤ 4*b) (hr : 8*((commMatrix f).rank+1)^3 ≤ 2^j)
    (hd : detCommComplexity f ≤ v) : Example s (d+j) (c+3*v) k q := by
  obtain ⟨A,B,_,_,_,_,g,h₁,h₂,h₃,h₄⟩ := he
  refine ⟨Input X A,Input Y B,inferInstance,inferInstance,inferInstance,inferInstance,
    gate f g,h₁.trans (rank_lower f g),?_,?_,fun a ha => propagate hm hq (h₄ a ha)⟩
  · rw [add_comm d,pow_add]
    exact (rank_upper f g).trans (Nat.mul_le_mul hr h₂)
  rw [add_comm c]
  exact (communication f g).trans (Nat.add_le_add (Nat.mul_le_mul_left _ hd) h₃)

end LogRank.ChoiceTree
