module

public import Variations.Energy

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module ReverseBounds

variable {K : Type} [Field K] [CharZero K] {b n i j N M r a z : ℕ}
  {P : Route K} {D : Finset ℕ}

def Rich (N M : ℕ) (D : Finset ℕ) := N ≤ (D.filter (fun x => M ≤ x)).card

lemma growth (rich : Rich N M D) (pos : 0 < M) (cheap : cost D a z < N) :
    M ≤ a ∧ a+M ≤ z := by
  have le : M ≤ a := by
    by_contra! lt
    have sub : D.filter (fun x => M ≤ x) ⊆ highRows D a := fun j hj =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,lt.trans_le (Finset.mem_filter.mp hj).2⟩
    have h := le_trans rich (Finset.card_le_card sub)
    unfold cost at cheap
    omega
  refine ⟨le,?_⟩
  by_contra! small
  let w := fun j => if M ≤ j then (1/2:ℝ) else 0
  have pay : Affordable D a z w := by
    constructor
    · simp [w,pos.ne']
    · intro j _; unfold w;split <;> norm_num
    · intro j _ _; unfold w;split <;> norm_num
    · intro j _ hs
      exact (ite_eq_right (by omega : ¬M ≤ j)).le
    intro j _ _ _ _ _
    unfold w
    split <;> split <;> norm_num
  have bound := pay.bound
  rw [Finset.mul_sum,show (fun j => 2*w j) = fun j => if M ≤ j then (1:ℝ) else 0 by
    funext j;unfold w;split <;> norm_num, Finset.sum_boole] at bound
  have h : (D.filter fun j => M ≤ j).card ≤ cost D a z := by exact_mod_cast bound
  exact cheap.not_ge (le_trans rich h)

namespace Route

def Good (P : Route K) (N n i : ℕ) := i < n ∧ P.loss ⊤ i < N

lemma Valid.growth (h : P.Valid b n) (good : P.Good N n i)
    (rich : Rich N M (P.old i)) (pos : 0 < M) :
    M ≤ P.a i ∧ P.a i + M ≤ P.z i :=
  Variations.growth rich pos ((h.charge good.1 ⊤).trans_lt good.2)

omit [CharZero K] in
lemma Valid.one (h : P.Valid b n) (hi : i ≤ n) (size : N ≤ i+1) : Rich N 1 (P.old i) := by
  have eq : (P.old i).filter (fun x => 1 ≤ x) = (P.old i).erase 0 := by
    ext j
    rw [Finset.mem_filter,Finset.mem_erase,and_comm]
    apply and_congr_left'
    omega
  have mem : 0 ∈ P.old i := h.subset (Nat.zero_le i) hi (by rw [h.init_rows]; simp)
  unfold Rich
  rw [eq,Finset.card_erase_of_mem mem,h.card hi]
  omega

omit [CharZero K] in
lemma Valid.new_rich (h : P.Valid b n) (hi : i ≤ n) {A : Finset ℕ} (size : N ≤ A.card)
    (early : ∀ j ∈ A, j < i) (big : ∀ j ∈ A, M ≤ P.z j) : Rich N M (P.old i) := by
  have sub : A.image P.z ⊆ (P.old i).filter (fun j => M ≤ j) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨h.new_mem (early k hk) hi,big _ hk⟩
  have inj : Set.InjOn P.z (A:Set ℕ) := by
    intro a ha d hd eq
    rcases lt_trichotomy a d with lt|le|gt
    · exact False.elim (h.distinct lt ((early d hd).trans_le hi) eq)
    · exact le
    exact False.elim (h.distinct gt ((early a ha).trans_le hi) eq.symm)
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj] at le
  exact size.trans le

end Route

end
end MultiplicationBudget.Variations
