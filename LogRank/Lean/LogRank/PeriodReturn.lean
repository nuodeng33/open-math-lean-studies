module

public import LogRank.PeriodContinue

/-! Recover a full row strip by translating representative columns into a dense block. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open LogRankConjecture
variable {G : Type} [AddCommGroup G] [Fintype G] {B : Finset G}
  {f : X → G → Bool} {c d L r : ℕ}

theorem shift_extract (q : Y → G) (hB : Fintype.card G ≤ 2^d * B.card) :
    Extracts (fun T => ∃ a : G, ∀ y ∈ T, a+q y ∈ B) (2^d) := by
  intro S
  let C (a : G) := S.filter fun y => a+q y ∈ B
  have he : ∑ a, (C a).card = S.card * B.card := by
    have ht (y) : ∑ a, (if a+q y ∈ B then 1 else 0 : ℕ) = B.card := by
      apply (Equiv.sum_comp (Equiv.addRight (q y)) (fun z => (if z ∈ B then 1 else 0 : ℕ))).trans
      simp
    simp only [C,card_filter]
    rw [sum_comm]
    simp only [ht,sum_const,smul_eq_mul]
  obtain ⟨a,_,hm⟩ := univ.exists_max_image (fun a => (C a).card) univ_nonempty
  have hu : (∑ a, (C a).card) ≤ Fintype.card G * (C a).card := by
    simpa using sum_le_card_nsmul univ (fun a => (C a).card) _ hm
  have hs := Nat.mul_le_mul_left S.card hB
  rw [← mul_assoc,show S.card * 2^d = 2^d * S.card by ring,mul_assoc,← he] at hs
  refine ⟨C a,filter_subset _ _,?_,a,fun _ hy => (mem_filter.mp hy).2⟩
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := G))
  apply (hs.trans (Nat.mul_le_mul_left _ hu)).trans_eq
  ring

omit [Fintype G] in
theorem translate_strip (hf : Fast f c) (q : Y → G) {T : Finset Y}
    (ht : ∃ a : G, ∀ y ∈ T, a+q y ∈ B)
    (b : Bool) (h : ∀ x, ∀ y ∈ B, f x y = b) :
    Computes (fun y : T => fun x => f x (q y)) c := by
  obtain ⟨a,ha⟩ := ht
  have hc := (post ((hf a).pullInputs id (fun y : T => q y)) b).swap
  have he : (Function.swap (fun x => fun y : T => Translates.change (a+·) f x (q y) ^^ b)) =
      (fun y : T => fun x => f x (q y)) := by
    funext y x
    simp [Function.swap,Translates.change,h _ _ (ha y y.property)]
  rw [← he]
  exact hc

end LogRank.Periods
