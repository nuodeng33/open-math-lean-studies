module

public import LogRank.EchoClose

/-! Allow a bounded number of mistakes anywhere in the positive
part of each score. The corrected column sets are exact. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


open Abundant
variable [Fintype X] [Fintype Y] [Fintype I]

def budget (r s : ℕ) := 2*s*(2*(r+1))

theorem noisy (hr : (bitMatrix f).rank ≤ r) [Nonempty Y]
    {M : Matrix I Y ℝ} (hi : Fintype.card I ≤ 2^r) (hk : M.rank ≤ k)
    (hs : 0 < s) (w : Bool) (hM : ∀ i, Fintype.card Y ≤ s*(test M i).card) :
    ∃ (L : Finset (Finset (Fin (length r (2*s))))) (J : Finset (Fin (length r (2*s))) → Finset X),
      L.card ≤ (length r (2*s)+1)^k ∧
      (∀ x, (∃ i, budget r s*missed f (test M i) w x ≤ Fintype.card Y) → x ∈ L.biUnion J) ∧
      ∀ t ∈ L, ∃ B : Finset Y, Fintype.card Y ≤ 2*s*B.card ∧
        ∀ x ∈ J t, ∀ y ∈ B, f x y = w := by
  obtain ⟨z,hz⟩ := close M hi (by positivity : 0 < 2*s)
  let J := fun t : Finset (Fin (length r (2*s))) =>
    univ.filter fun x => ∃ i, tag M z i = t ∧ budget r s * missed f (test M i) w x ≤ Fintype.card Y
  refine ⟨univ.image (tag M z),J,count M z hk,?_,?_⟩
  · rintro x ⟨i,h⟩
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_univ i),
      mem_filter.mpr ⟨mem_univ _,i,rfl,h⟩⟩
  intro t ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  obtain ⟨B,hB,hx⟩ := Asym.clean (show (commMatrix f).rank ≤ r from hr) (test M i) w
  refine ⟨B,(hM i).trans ((Nat.mul_le_mul_left s hB).trans_eq (by ring)),?_⟩
  intro x h
  apply hx x
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  obtain ⟨j,hj,hj'⟩ := (mem_filter.mp h).2
  have hh := Nat.mul_le_mul_left (budget r s) (misses (f x) (test M i) (test M j) w)
  rw [mul_add] at hh
  have he : budget r s * missed f (test M i) w x < 2 * Fintype.card Y :=
    hh.trans_lt (by rw [two_mul]; exact Nat.add_lt_add_of_lt_of_le (hz i j hj.symm) hj')
  apply Nat.lt_of_mul_lt_mul_left (a := 2*s)
  rw [← mul_assoc, mul_assoc 2 s (test M i).card]
  exact he.trans_le (Nat.mul_le_mul_left _ (hM i))

end LogRank.Echo
