module

public import LogRank.EchoTags
public import LogRank.AsymClean
public import LogRank.EchoCylinder

/-! Many different positive witnesses with a common short trace
can be replaced by one common, exact, monochromatic column set. -/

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

theorem predict (hr : (bitMatrix f).rank ≤ r) [Nonempty Y]
    {M : Matrix I Y ℝ} (hi : Fintype.card I ≤ 2^r) (hk : M.rank ≤ k)
    (hs : 0 < s) (w : Bool) (hM : ∀ i, Fintype.card Y ≤
      s*(univ.filter fun y => 0 < M i y).card) :
    ∃ (L : Finset (Finset (Fin (length r s)))) (J : Finset (Fin (length r s)) → Finset X),
      L.card ≤ (length r s+1)^k ∧
      (∀ x, (∃ i, ∀ y, 0 < M i y → f x y = w) → x ∈ L.biUnion J) ∧
      ∀ t ∈ L, ∃ B : Finset Y, Fintype.card Y ≤ 2*s*B.card ∧
        ∀ x ∈ J t, ∀ y ∈ B, f x y = w := by
  obtain ⟨z,hz⟩ := sample hr M hi hs w
  let J := fun t : Finset (Fin (length r s)) =>
    univ.filter fun x => ∀ j ∈ t, f x (z j) = w
  refine ⟨univ.image (tag M z),J,count M z hk,?_,?_⟩
  · rintro x ⟨i,h⟩
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_univ i),
      mem_filter.mpr ⟨mem_univ _,fun j hj => h _ ((mem_tag ..).mp hj)⟩⟩
  intro t ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  let A := univ.filter fun y => 0 < M i y
  obtain ⟨B,hB,hx⟩ := Asym.clean (show (commMatrix f).rank ≤ r from hr) A w
  refine ⟨B,(hM i).trans ((Nat.mul_le_mul_left s hB).trans_eq (by ring)),?_⟩
  intro x h
  apply hx x
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := s)
  rw [← mul_assoc]
  exact (hz i x (fun j hj => (mem_filter.mp h).2 j ((mem_tag ..).mpr hj))).trans_le (hM i)

end LogRank.Echo
