import DupleMenu
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

namespace Duple

open Finset

def Arrangement (u v l t : ℕ) (z w : ℤ) :=
  ∃ A B P Q : Finset (Fin l),
    A.card=u ∧ B.card=v ∧ (A ∩ B).card=t ∧
    Disjoint A P ∧ Disjoint B Q ∧
    2*(P.card:ℤ)-l=z ∧ 2*(Q.card:ℤ)-l=w

theorem arrange {u v l t : ℕ} {z w : ℤ} (h : feasible u v l t z w) :
    Arrangement u v l t z w := by
  obtain ⟨M,r,e⟩ := h
  unfold allowed at r
  obtain ⟨A,_,a⟩ := exists_subset_card_eq (s:=univ) (n:=u)
    (show u ≤ (univ : Finset (Fin l)).card by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨O,o,b⟩ := exists_subset_card_eq (s:=A) (n:=t) (by omega)
  obtain ⟨R,f,c⟩ := exists_subset_card_eq (s:=Aᶜ) (n:=M.right)
    (by rw [card_compl,Fintype.card_fin]; omega)
  have m : Disjoint A R := subset_compl_iff_disjoint_left.mp f
  have s : (O ∪ R).card=v := by
    rw [card_union_of_disjoint (m.mono_left o)]
    omega
  have k : A ∩ (O ∪ R) = O := by
    ext x
    simp only [mem_inter,mem_union]
    have y : x ∈ O → x ∈ A := fun d => o d
    have g : x ∈ A → x ∉ R := fun d => disjoint_left.mp m d
    tauto
  obtain ⟨P,p,pp⟩ := exists_subset_card_eq (s:=Aᶜ) (n:=M.plusL)
    (by rw [card_compl,Fintype.card_fin]; omega)
  obtain ⟨Q,q,qq⟩ := exists_subset_card_eq (s:=(O ∪ R)ᶜ) (n:=M.plusR)
    (by rw [card_compl,Fintype.card_fin]; omega)
  refine ⟨A,O ∪ R,P,Q,a,s,by rw [k,b],subset_compl_iff_disjoint_left.mp p,
    subset_compl_iff_disjoint_left.mp q,by omega,by omega⟩

theorem packed {u v l : ℕ} {z w : ℤ} (h : limits u v l z w) :
    Arrangement u v l (u+v-l) z w := arrange (minimum h).1

end Duple
