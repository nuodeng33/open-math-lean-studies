module

public import ShiftProfiles.Ladder

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule Variations.Route

variable {K : Type} [Field K] [CharZero K] {P : Route K}
  {b r n i N M k a t l s : ℕ} {p : K[X]} {v : ℝ}

omit [CharZero K] in
theorem limited_tail {V U E : Space K} {c : ℕ} (h : Cut k l r c V U E)
    (pn : 0 < N) (pay : totalCost (k+l)-r ≤ l*N) : Limited r N V := by
  rintro x ⟨u,hu,free⟩
  have cost := h.independence free hu
  by_contra! bad
  have hi := Nat.mul_le_mul_left (2*l+1) (show N+1 ≤ x by omega)
  rw [Nat.mul_add,mul_one,Nat.add_mul,mul_assoc,one_mul] at hi
  omega

def affordable (P : Route K) (N i k : ℕ) :=
  (Finset.range k).filter fun j => i ≤ j ∧ P.loss ⊤ j < N

lemma count_affordable (P : Route K) (N i k : ℕ) :
    k ≤ i + (P.expensive N k).card + (affordable P N i k).card := by
  have sub : Finset.range k ⊆ Finset.range i ∪ P.expensive N k ∪ affordable P N i k := by
    intro j hj
    rcases lt_or_ge j i with lt|ge
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr lt))
    rcases lt_or_ge (P.loss ⊤ j) N with low|high
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,ge,low⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,high⟩))
  have le := (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right (Finset.card_union_le ..) _))
  rwa [Finset.card_range,Finset.card_range] at le

theorem terminal (h : P.Valid b n) (hit : p ∈ P.V n) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    (pn : 0 < N) (gap : i+a ≤ k) (last : k+a ≤ n)
    (pay : 2*(totalCost n-r) ≤ a*N)
    (fit : 2*(20*N+t*(18*N)) ≤ a) (start : N ≤ i+2)
    (big : (r:ℝ) < v) (goal : (s:ℝ)*(2*r+1) ≤ v)
    (stop : (N:ℝ) < (3/2:ℝ)^t * ((s:ℝ)-1)) :
    ¬ Wide r (5*N) (P.V i) v := by
  intro wide
  have hk : k ≤ n := by omega
  let l := n-k
  have eq : k+l = n := by unfold l; omega
  obtain ⟨U,E,cut⟩ := Valid.cut (P := P) (b := b) (k := k) (l := l) (by rwa [eq])
    (p := p) (by rwa [eq]) hd hi
  have lim := limited_tail cut pn (by
    rw [eq]
    have := Nat.mul_le_mul_right N (show a ≤ l by omega)
    omega)
  have pay' := h.charges_le hit hd hi
  have many : 2*(P.expensive N k).card ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ pn
    rw [mul_assoc]
    have := P.expensive_cost N hk
    omega
  have count := count_affordable P N i k
  have size : 20*N+t*(18*N) ≤ (affordable P N i k).card := by omega
  apply stop.not_ge
  refine cannot_be_wide h hk pn lim wide big goal (by omega) start
    (fun _ hj => (Finset.mem_filter.mp hj).2.1)
    (fun _ hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1) ?_ size
  intro j hj
  obtain ⟨mem,_,fee⟩ := Finset.mem_filter.mp hj
  exact ⟨(Finset.mem_range.mp mem).trans_le hk,fee⟩

end
end MultiplicationBudget.ShiftProfiles
