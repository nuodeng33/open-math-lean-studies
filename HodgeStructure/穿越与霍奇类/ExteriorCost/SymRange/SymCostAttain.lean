import SymCostEqual

namespace SymCost

open Finset

variable {n h r D t k : ℕ} {P : Point n}

theorem active_sum {M : Type*} [AddCommMonoid M]
    (e : Fin (2*D) ≃ Fin t × ↥(cloud n h)) (hp : P ∈ cloud n h) (f : Point n → M) :
    (∑ j with P ∈ winners (e j).2.val h, f (e j).2.val) =
      t • ∑ A ∈ winners P h, f A := by
  rw [sum_filter,← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  have he (A : ↥(cloud n h)) :
      P ∈ winners A.val h ↔ 0 < score (vector P) A.val := by
    rw [winners,mem_filter,score_symm]
    exact and_iff_right hp
  simp only [Equiv.apply_symm_apply,he]
  rw [sum_const,card_univ,Fintype.card_fin]
  rw [sum_coe_sort (cloud n h) (fun A => if 0 < score (vector P) A then f A else 0),
    winners,sum_filter]

theorem active_size (e : Fin (2*D) ≃ Fin t × ↥(cloud n h)) (hp : P ∈ cloud n h)
    (hn : n=2*h) (ho : h%2=1) (hs : 2*D=t*n.choose h) :
    #(univ.filter (fun j => P ∈ winners (e j).2.val h)) = D := by
  have hu := active_sum e hp (fun _ => (1:ℕ))
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hu
  have hr := half_winners P hn (by rwa [cloud_iff.mp hp])
  rw [← hr,show t*(2*#(winners P h))=2*(t*#(winners P h)) by ring] at hs
  omega

noncomputable def assemble (hn : n=2*h) (hh : 0<h) (ho : h%2=1)
    (he : room h h=n*r) (hs : 2*D=t*n.choose h) :
    Common n h (t*r) D D := by
  let e : Fin (2*D) ≃ Fin t × ↥(cloud n h) := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,cloud_size,hs])
  refine ⟨fun j => vector (e j).2.val,fun j => winners (e j).2.val h,
    ?_,fun _ => filter_subset _ _,fun _ hp => (active_size e hp hn ho hs).le,?_⟩
  · intro j i
    rcases sign_bin (e j).2.val i with h|h <;> rw [h] <;> norm_num
  · intro P hp i
    have hu := active_sum e hp (fun A => vector A i)
    change _ = t • totals P h i at hu
    rw [totals_vector hn hp hh he,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul] at hu
    exact hu

theorem sharp_six (a : ℕ) :
    Nonempty (Common 6 3 (4*a) (10*a) (10*a)) ∧
    ∀ D k, Common 6 3 (4*a) D k → 10*a ≤ D ∧ (D=10*a → 10*a ≤ k) := by
  constructor
  · rw [Nat.mul_comm 4]
    exact ⟨assemble (r:=4) rfl (by decide) (by decide)
      (by simp only [room,sum_range_succ,sum_range_zero];decide)
      (by rw [show Nat.choose 6 3=20 by decide];omega)⟩
  · intro D k w
    obtain ⟨hu,hv⟩ := six_unrestricted w
    exact ⟨by omega,fun h => by have := hv (by omega);omega⟩

theorem sharp_decade (a : ℕ) :
    Nonempty (Common 10 5 (36*a) (126*a) (126*a)) ∧
    ∀ D k, Common 10 5 (36*a) D k → 126*a ≤ D ∧ (D=126*a → 126*a ≤ k) := by
  constructor
  · rw [Nat.mul_comm 36]
    exact ⟨assemble (r:=36) rfl (by decide) (by decide)
      (by simp only [room,sum_range_succ,sum_range_zero];decide)
      (by rw [show Nat.choose 10 5=252 by decide];omega)⟩
  · intro D k w
    obtain ⟨hu,hv⟩ := ten_unrestricted w
    exact ⟨by omega,fun h => by have := hv (by omega);omega⟩

end SymCost
