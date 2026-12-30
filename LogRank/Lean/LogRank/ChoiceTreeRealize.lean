module

public import LogRank.ChoiceTreeWords
public import LogRank.ChoiceProjection

/-! On large sets of words any specified sequence of branch bits can be realized. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock JointAddress JointSelect
variable {s ℓ j p v : ℕ} {t ε : ℝ}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}

theorem realize (hf : Mixed f (b+s)) {U : Finset (W X s)} {V : Finset (W Y s)}
    (hu : Fintype.card (W X s) ≤ 2^b*U.card)
    (hv : Fintype.card (W Y s) ≤ 2^b*V.card)
    (z : W Bool s) : ∃ x ∈ U, ∃ y ∈ V, (fun i => f (x i) (y i)) = z := by
  induction s generalizing b with
  | zero =>
    exact ⟨Fin.elim0,empty_word hu _,Fin.elim0,empty_word hv _,Subsingleton.elim _ _⟩
  | succ s ih =>
    have h : Mixed f (b+1) := smaller hf (by omega)
    obtain ⟨i,hi,j,hj,he⟩ := h _ _ (retain (same_size hu)) (retain (same_size hv)) (z 0)
    have h' : Mixed f (b+1+s) := by rwa [show b+1+s = b+(s+1) by omega]
    obtain ⟨x,hx,y,hy,hw⟩ := ih h' (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (fun t => z t.succ)
    refine ⟨Fin.cons i x,recombine hx,Fin.cons j y,recombine hy,?_⟩
    funext t
    cases t using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using he
    | succ l => simpa only [Fin.cons_succ] using congrFun hw l

theorem common {P Q : Finset Branch} (hp : 5 ≤ P.card) (hq : 5 ≤ Q.card) :
    ∃ z ∈ P, z ∈ Q := by
  have hl := card_union_add_card_inter P Q
  have hh : (P ∪ Q).card ≤ 8 := (card_le_univ _).trans_eq (by simp [Branch])
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (P ∩ Q).card)
  exact ⟨z,mem_inter.mp hz⟩

end LogRank.ChoiceTree
