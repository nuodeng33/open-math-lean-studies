module

public import CutRanks.Cut

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open ReverseBounds Module Submodule

variable {K : Type} [Field K] {V U E S T : Space K} {k l r c n m : ℕ}

lemma relative_complement (h : Bound V n) (hs : S ≤ V) :
    ∃ T : Space K, S ⊔ T = V ∧ Disjoint S T ∧
      Bound T (n-finrank K S) ∧ finrank K S + finrank K T = finrank K V := by
  obtain ⟨A,hA⟩ := S.exists_isCompl
  let T := A ⊓ V
  have sub : T ≤ V := inf_le_right
  have h₁ : S ⊔ T = V := by
    rw [show S ⊔ T = (S ⊔ A) ⊓ V from (sup_inf_assoc_of_le A hs).symm,
      hA.sup_eq_top,top_inf_eq]
  have h₂ : Disjoint S T := hA.disjoint.mono_right inf_le_left
  have := (h.mono hs).finite
  have := (h.mono sub).finite
  have dim := finrank_sup_add_finrank_inf_eq S T
  rw [h₁,h₂.eq_bot] at dim
  simp only [finrank_bot,Nat.add_zero] at dim
  have := h.le
  exact ⟨T,h₁,h₂,⟨inferInstance,by omega⟩,dim.symm⟩

lemma subrank (v : Bound V n) (w : Bound U m) (h : S ≤ V ⊔ U) (z : Bound S k) :
    finrank K S ≤ finrank K ↥(V ⊓ S) + finrank K U := by
  have := v.finite
  have := z.finite
  have hh := (v.sharp.sup w.sharp).mono (sup_le (show V ≤ V ⊔ U from le_sup_left) h)
  have c₁ := hh.le
  have c₂ := finrank_sup_add_finrank_inf_eq V S
  omega

def totalCost (n : ℕ) := n^2 + 4*n + 1

namespace Cut

theorem combined (h : Cut k l r c V U E) :
    finrank K ↥(V*U ⊔ low K r) + c ≤ totalCost (k+l) + 1 := by
  have rest : Bound E (finrank K E) := ⟨h.rest,le_rfl⟩
  have hs := (((h.left.mul h.right).sup rest).mono
    (sup_le (show V*U ≤ V*U ⊔ E from le_sup_left) h.image)).le
  unfold totalCost
  nlinarith only [hs,h.cost]

theorem reverse_size (h : Cut k l r c V U E) :
    r+c+(k+2)*(2*l+1) ≤ totalCost (k+l) + (k+2)*finrank K U := by
  have rest : Bound E (finrank K E) := ⟨h.rest,le_rfl⟩
  have hs := (((h.left.mul h.right.sharp).sup rest).mono h.image).le
  rw [low_dim] at hs
  unfold totalCost
  nlinarith only [hs,h.cost]

theorem low_product (h : Cut k l r c V U E) (hs : S ≤ V) :
    r+c+finrank K S*(2*l+1) ≤ totalCost (k+l) + finrank K ↥(S*U ⊓ low K r) := by
  obtain ⟨T,he,_,ht,_⟩ := relative_complement h.left hs
  have rest : Bound E (finrank K E) := ⟨h.rest,le_rfl⟩
  have hit := h.image
  rw [←he,Submodule.sup_mul,sup_assoc] at hit
  have part := (h.left.mono hs).mul h.right
  have rest' := (ht.mul h.right).sup rest
  have eq := subrank part rest' hit (low_bound K r)
  rw [low_dim] at eq
  have dim := (h.left.mono hs).le
  have id : (k+2-finrank K S)*(2*l+1) + finrank K S*(2*l+1) =
      (k+2)*(2*l+1) := by rw [←Nat.add_mul,Nat.sub_add_cancel dim]
  unfold totalCost
  nlinarith only [eq,h.cost,rest'.le,id]

end Cut

end
end MultiplicationBudget.CutRanks
