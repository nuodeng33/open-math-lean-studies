import SymCostTransfer

namespace SymCost
open Finset

abbrev Point (n : ℕ) := Finset (Fin n)
def cloud (n h : ℕ) : Finset (Point n) := univ.powersetCard h
variable {n h : ℕ} {P A : Point n}

@[simp] theorem cloud_iff : P ∈ cloud n h ↔ #P=h := by
  simp [cloud]

@[simp] theorem cloud_size (n h : ℕ) : #(cloud n h) = n.choose h := by
  simp [cloud]

theorem cloud_flip (hn : n=2*h) (hp : P ∈ cloud n h) : Pᶜ ∈ cloud n h := by
  rw [cloud_iff,card_compl,Fintype.card_fin,cloud_iff.mp hp]
  omega

def score (x : Vec n) (P : Point n) : ℚ := ∑ i, vector P i * x i

def sweep (S : Finset (Point n)) (x : Vec n) : ℚ := ∑ P ∈ S, score x P

theorem score_flip (x : Vec n) (P : Point n) : score x Pᶜ = -score x P := by
  unfold score
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ P <;> simp [vector,hi]

theorem score_sum (x : Vec n) (P : Point n) :
    score x P = 2*(∑ i ∈ P,x i) - ∑ i,x i := by
  unfold score
  have he (i : Fin n) :
      vector P i*x i = 2*(if i ∈ P then x i else 0)-x i := by
    by_cases hi : i ∈ P <;> simp [vector,hi]
    ring
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem vector_sum (A P : Point n) :
    ∑ i ∈ P, vector A i = 2*(#(P ∩ A):ℚ)-#P := by
  have he (i : Fin n) : vector A i = (if i ∈ A then (2:ℚ) else 0)-1 := by
    by_cases hi : i ∈ A <;> simp [vector,hi]
    norm_num
  simp_rw [he]
  rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm]

theorem corner_score (A : Point n) (hn : n=2*h) (hp : P ∈ cloud n h) :
    score (vector A) P = 2*(2*(#(P ∩ A):ℚ)-#A) := by
  rw [score_sum,vector_sum,vector_sum,univ_inter,card_univ,Fintype.card_fin,cloud_iff.mp hp]
  have he : (n:ℚ)=2*h := by exact_mod_cast hn
  linarith only [he]

theorem to_corner (S : Finset (Point n)) (x : Vec n) (hx : Bounded x) :
    ∃ A : Point n, sweep S x ≤ sweep S (vector A) := by
  let w := fun i => ∑ P ∈ S,vector P i
  let A := univ.filter fun i => 0 ≤ w i
  refine ⟨A,?_⟩
  unfold sweep score
  rw [sum_comm,sum_comm (s:=S)]
  apply sum_le_sum
  intro i _
  rw [← sum_mul,← sum_mul]
  change w i*x i ≤ w i*vector A i
  by_cases hi : 0 ≤ w i
  · rw [show vector A i = 1 by simp [vector,A,hi]]
    exact mul_le_mul_of_nonneg_left (hx i).2 hi
  · rw [show vector A i = -1 by simp [vector,A,hi]]
    exact mul_le_mul_of_nonpos_left (hx i).1 (le_of_not_ge hi)

end SymCost
