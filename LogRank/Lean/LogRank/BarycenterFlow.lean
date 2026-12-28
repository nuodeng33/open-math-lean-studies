module

public import LogRank.CoupledMove

/-! Arbitrarily weighted finite families of moves. The total
price only sees unmatched state mass after allowable identifications.
No common time order is required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Polynomial
variable {n d k r : ℕ} {a b M : ℝ} {P : ℝ[X]}

variable {g : Curve r} {p q : Vec r} {L : Set (Vec r)} {σ : ℝ}

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
    {F : Matrix A B ℝ} {w : I → ℝ}

variable {Z J : Type} [Fintype Z] [Fintype J] {c : ℝ}

section Routing

variable (W : J → ℝ) (M : J → Move A B) (s t : ∀ j, Fin (M j).count → Z)

open scoped Classical in
def net (z : Z) :=
  ∑ j, ∑ i, W j*(M j).weight i*((if s j i = z then 1 else 0)-(if t j i = z then 1 else 0))

def imbalance := ∑ z, max (net W M s t z) 0

theorem account (v : Z → ℝ) :
    ∑ j, W j * (∑ i, (M j).weight i*(v (s j i)-v (t j i))) =
    ∑ z, net W M s t z * v z := by
  classical
  simp only [net,sum_mul]
  rw [sum_comm (s := (univ : Finset Z))]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum,sum_comm (s := (univ : Finset Z))]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc,← mul_sum,sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,
    Fintype.sum_ite_eq]

theorem flow (hf : ∀ x y, |F x y| ≤ 1) (hw : ∀ j, 0 ≤ W j)
    (v : Z → State A B) (hs : ∀ j i, Same F ((M j).start i) (v (s j i)))
    (ht : ∀ j i, Same F ((M j).stop i) (v (t j i))) :
    ∑ j, W j * (M j).change F ≤ 16*scale F.rank * imbalance W M s t := by
  obtain ⟨T,hc,hi⟩ := controls hf
  let V := fun z => read T (v z)
  have hu (z) : V z ∈ Set.Icc 0 (16*scale F.rank) :=
    hc.bound _ _ (v z).left_ok (v z).right_ok
  have he (j : J) : W j * (M j).change F ≤
      W j * (∑ i, (M j).weight i*(V (s j i)-V (t j i))) :=
    mul_le_mul_of_nonneg_left (hc.move hi _ _ _ (hs j) (ht j)) (hw j)
  apply (sum_le_sum (s := univ) fun j _ => he j).trans
  rw [account W M s t V,imbalance,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_comm (16*scale F.rank)]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (hu z).1).trans
    (mul_le_mul_of_nonneg_left (hu z).2 (le_max_right _ _))

end Routing

end LogRank.Saddle
