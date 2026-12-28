import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic
namespace Chapter10.WeakJacobian.Paper.Pert
open Finset
open scoped BigOperators
noncomputable section
theorem sphere_vertex_double_count {X:Type*} [DecidableEq X] (V:Finset X) (A:X→Finset (Fin 35))
    (pair:∀ a b:Fin 35,a<b→(V.filter (fun x=>a∈A x ∧ b∈A x)).card=2)
    (size:∀ x∈V,(A x).card=2 ∨ (A x).card=4)
    (ord:(V.filter (fun x=>(A x).card=2)).card=770) :
    (V.filter (fun x=>(A x).card=4)).card=70 ∧ V.card=840 := by
  classical
  let K:Finset (Finset (Fin 35)):=univ.powersetCard 2
  have kc:K.card=595:=by dsimp [K];rw [card_powersetCard];decide
  have pk (p:Finset (Fin 35)) (hp:p∈K):(V.filter (fun x=>p⊆A x)).card=2:=by
    obtain ⟨a,b,ne,pe⟩:=card_eq_two.mp (mem_powersetCard.mp hp).2
    rcases lt_or_gt_of_ne ne with ab|ba
    · simpa [pe,insert_subset_iff,singleton_subset_iff] using pair a b ab
    · simpa [pe,insert_subset_iff,singleton_subset_iff,and_comm] using pair b a ba
  have px (x:X):(K.filter (fun p=>p⊆A x)).card=(A x).card.choose 2 :=by
    have e:K.filter (fun p=>p⊆A x)=(A x).powersetCard 2:=by
      ext p;simp only [K,mem_filter,mem_powersetCard,subset_univ,true_and];exact and_comm
    rw [e,card_powersetCard]
  have dbl :(∑ x∈V,(A x).card.choose 2) = ∑ p∈K,(V.filter (fun x=>p⊆A x)).card :=by
    calc
      _ = ∑ x∈V, ∑ p∈K, if p⊆A x then (1:ℕ) else 0 := by
        apply sum_congr rfl;intro x _;rw [Finset.sum_boole,px];simp
      _ = ∑ p∈K, ∑ x∈V, if p⊆A x then (1:ℕ) else 0 := Finset.sum_comm
      _ = _ := by simp [Finset.sum_boole]
  have total :(∑ x∈V,(A x).card.choose 2)=1190 := by
    rw [dbl,Finset.sum_const_nat pk,kc]
  have weights (x:X)(hx:x∈V):(A x).card.choose 2=(if (A x).card=2 then 1 else 0)+(if (A x).card=4 then 6 else 0) :=by
    rcases size x hx with h|h <;> rw [h] <;> decide
  rw [sum_congr rfl weights,sum_add_distrib,Finset.sum_boole,←sum_filter] at total
  simp only [sum_const,smul_eq_mul,ord] at total
  have split:=V.card_filter_add_card_filter_not (fun x=>(A x).card=2)
  have e:V.filter (fun x=>¬(A x).card=2)=V.filter (fun x=>(A x).card=4):=by
    ext x;simp only [mem_filter];apply and_congr_right
    intro hx;rcases size x hx with h|h <;> rw [h] <;> decide
  rw [e,ord] at split
  omega
#print axioms sphere_vertex_double_count
end
end Chapter10.WeakJacobian.Paper.Pert
