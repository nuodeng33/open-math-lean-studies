module

public import Variations.Ladder

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule

variable {K : Type} [Field K] [CharZero K] {A : Finset ℕ}
  {n t k l N b r s e : ℕ} {P : Route K} {p : K[X]}

omit [CharZero K] in
lemma limited_by_cut {V U E : Space K} {c : ℕ} (h : Cut k l r c V U E)
    (pn : 0 < N) (half : k ≤ l) (pay : 4*(totalCost (k+l)-r) ≤ (k+l)*N) :
    Limited r N V := by
  rintro a ⟨u,hu,free⟩
  have lo := h.independence free hu
  by_contra! lt
  have hi := Nat.mul_le_mul_left (2*l+1) (show N+1 ≤ a by omega)
  have hm := Nat.mul_le_mul_right N (show k+l < 2*l+1 by omega).le
  rw [Nat.mul_add,mul_one] at hi
  have ps : 0 < (2*l+1)*N := by positivity
  omega

namespace Route

def cheap (P : Route K) (N k : ℕ) := (Finset.range k).filter (fun i =>
  N ≤ i+1 ∧ P.loss ⊤ i < N)

def expensive (P : Route K) (N k : ℕ) := (Finset.range k).filter (fun i => N ≤ P.loss ⊤ i)

theorem count_both (P : Route K) (N k : ℕ) :
    k ≤ (P.cheap N k).card + (P.expensive N k).card + N := by
  have sub : Finset.range k ⊆ P.cheap N k ∪ P.expensive N k ∪ Finset.range N := by
    intro i hi
    rcases lt_or_ge i N with lt|ge
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr lt)
    apply Finset.mem_union_left
    rcases lt_or_ge (P.loss ⊤ i) N with low|big
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,by omega,low⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,big⟩)
  have h := (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right (Finset.card_union_le ..) _))
  rwa [Finset.card_range,Finset.card_range] at h

lemma expensive_cost (P : Route K) (N : ℕ) (hk : k ≤ n) :
    (P.expensive N k).card*N ≤ P.charges n := by
  have sub : P.expensive N k ⊆ Finset.range n :=
    (Finset.filter_subset ..).trans (Finset.range_mono hk)
  calc
    _ = ∑ _i ∈ P.expensive N k, N := by rw [Finset.sum_const,smul_eq_mul]
    _ ≤ ∑ i ∈ P.expensive N k, P.loss ⊤ i :=
      Finset.sum_le_sum (fun _ hi => (Finset.mem_filter.mp hi).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset sub

lemma Valid.enough (h : P.Valid b n) (hk : k ≤ n) (N : ℕ) :
    P.Ready n N 1 (P.cheap N k) := by
  intro i hi
  obtain ⟨mem,hn,low⟩ := Finset.mem_filter.mp hi
  have lt := (Finset.mem_range.mp mem).trans_le hk
  exact ⟨⟨lt,low⟩,h.one lt.le hn⟩

theorem Valid.count (h : P.Valid b n) (hit : p ∈ P.V n) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i.val))
    (pn : 0 < N) (pay : 4*(totalCost n-r) ≤ n*N) (init : 2*r < 2^s) (stop : N < rise t) :
    n < 4*N*(1+s+18*t) := by
  let k := n/2
  let l := n-k
  have eq : k+l=n := by unfold l k;omega
  have hk : k ≤ n := by omega
  have half : k ≤ l := by unfold k l;omega
  have hk' : n ≤ 2*k+1 := by unfold k;omega
  obtain ⟨U,E,cut⟩ := Valid.cut (P := P) (b := b) (k := k) (l := l) (by rwa [eq])
    (p := p) (by rwa [eq]) hd hi
  have lim := limited_by_cut cut pn half (by rwa [eq])
  have size := (h.enough hk N).limit h hk pn lim
    (fun _ hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1) init stop
  have le := P.expensive_cost N hk
  have bound := h.charges_le hit hd hi
  have a : 4*(P.expensive N k).card ≤ n := by
    apply le_of_mul_le_mul_right _ pn
    rw [mul_assoc]
    omega
  have total := count_both P N k
  nlinarith only [size,total,a,hk']

end Route

end
end MultiplicationBudget.Variations
