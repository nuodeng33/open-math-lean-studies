import KSFinalRtEdges
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin

namespace KSFinal
namespace RealTree

open RealPairs

variable {ι : Type*} [Fintype ι]

abbrev Tokens (x : Counts ι) := Σ i, Fin (x i)

def Covers (x y : Counts ι) : Prop := ∀ i, x i ≤ y i ∧ x i % 2 = y i % 2

/-- Each token on one side is matched to exactly one on the other. -/
def Packing (a b : Counts ι) (n : ℕ) : Prop :=
  ∃ x y, Covers a x ∧ Covers b y ∧
    Fintype.card (Tokens x) = n ∧ Nonempty (Tokens x ≃ Tokens y)

theorem token_total (x : Counts ι) : Fintype.card (Tokens x) = total x := by
  simp [Tokens,total,Fintype.card_sigma]

theorem Packing.lower {a b : Counts ι} {n : ℕ} (h : Packing a b n) :
    level a b ≤ n := by
  obtain ⟨x,y,hx,hy,e,⟨m⟩⟩ := h
  have f := Fintype.card_congr m
  rw [token_total,token_total] at f
  rw [token_total] at e
  have ax : total a ≤ total x := Finset.sum_le_sum fun i _ => (hx i).1
  have by' : total b ≤ total y := Finset.sum_le_sum fun i _ => (hy i).1
  unfold level
  omega

theorem pack_one (o : ι) (x : Counts ι) {n : ℕ}
    (h : total x ≤ n) (e : total x % 2 = n % 2) :
    ∃ y, Covers x y ∧ Fintype.card (Tokens y) = n := by
  classical
  let d := n - total x
  refine ⟨x + spike o d,?_,?_⟩
  · intro i
    by_cases eq : i = o
    · have hd : d % 2 = 0 := by unfold d; omega
      subst i
      simp [spike,Nat.add_mod,hd]
    simp [spike,eq]
  · rw [token_total,total_add,total_spike]
    exact Nat.add_sub_of_le h

theorem complete_grid (o : ι) (a b : Counts ι) (p : total a % 2 = total b % 2) :
    Packing a b (level a b) ∧ ∀ n, Packing a b n → level a b ≤ n := by
  have h : total a % 2 = level a b % 2 := by
    unfold level
    rcases le_total (total a) (total b) with h | h
    · rwa [max_eq_right h]
    rw [max_eq_left h]
  obtain ⟨x,hx,cx⟩ := pack_one o a (le_max_left _ _) h
  obtain ⟨y,hy,cy⟩ := pack_one o b (le_max_right _ _) (p.symm.trans h)
  exact ⟨⟨x,y,hx,hy,cx,⟨Fintype.equivOfCardEq (cx.trans cy.symm)⟩⟩,
    fun _ hs => hs.lower⟩

end RealTree
end KSFinal
