module

public import LogRank.CubeSlices
public import LogRank.RowCodesReduced

/-! Two disjoint nonsingular minors cost a fixed exponential factor in
the number of valid bit strings. All counts are exact natural numbers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.TwinMinor
open Finset

variable {X Y : Type} {r k : ℕ} {A : Matrix Y (Fin r) ℝ}

theorem strings_bound (W : TwinMinor A k) (S : Finset (Fin r → Bool))
    (hS : ∀ x ∈ S, admissible A x) :
    S.card ^ 2 * 4 ^ k ≤ 4 ^ r * 3 ^ k := by
  classical
  have hm : S.card ≤ (12 ^ k).sqrt * (S.image W.remaining).card := by
    apply Finset.card_le_mul_card_image
    intro b hb
    obtain ⟨z, _, rfl⟩ := mem_image.mp hb
    rw [Nat.le_sqrt, ← sq]
    exact W.fixed_bound _ (fun x hx => hS x (mem_filter.mp hx).1) z
      (fun _ hx => (mem_filter.mp hx).2)
  have ho : (S.image W.remaining).card ≤ 2 ^ (W.occupiedᶜ).card := by
    apply Finset.card_le_univ _ |>.trans
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, le_refl]
  have hs : (12 ^ k).sqrt ^ 2 ≤ 12 ^ k := by
    rw [sq]
    exact Nat.le_sqrt.mp le_rfl
  have hj : (W.occupiedᶜ).card + (k+k) = r := by
    rw [← W.count_occupied,card_compl_add_card,Fintype.card_fin]
  calc
    _ ≤ ((12 ^ k).sqrt * 2 ^ (W.occupiedᶜ).card) ^ 2 * 4 ^ k :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hm.trans (Nat.mul_le_mul_left _ ho)) _)
    _ ≤ (12 ^ k * (2 ^ (W.occupiedᶜ).card) ^ 2) * 4 ^ k := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)
    _ = (4 ^ (W.occupiedᶜ).card * 4 ^ (k+k)) * 3 ^ k := by
      rw [show (12 : ℕ) = 4 * 3 by decide,mul_pow, pow_add,
        ← pow_mul, Nat.mul_comm _ 2, pow_mul,show (2:ℕ)^2 = 4 by decide]
      ring
    _ = _ := by rw [← pow_add, hj]

theorem rows_bound [Fintype X] [Fintype Y] {f : X → Y → Bool} (W : TwinMinor A k)
    (code : X → Fin r → Bool)
    (h : ∀ x y, bitMatrix f x y = ∑ j, A y j * (if code x j then 1 else 0)) :
    Fintype.card (Set.range f) ^ 2 * 4 ^ k ≤ 4 ^ r * 3 ^ k := by
  classical
  let encode := fun z : Set.range f => code (representative f z)
  have hi : Function.Injective encode := by
    intro a b he
    have e : code (representative f a) = code (representative f b) := he
    apply Subtype.ext
    rw [← representative_apply f a, ← representative_apply f b]
    funext y
    have hf : bitMatrix f (representative f a) y = bitMatrix f (representative f b) y := by
      rw [h, h, e]
    cases ha : f (representative f a) y <;> cases hb : f (representative f b) y <;>
      simp [ha,hb] at hf ⊢
  have hh := W.strings_bound (univ.image encode) (by
    intro v hv y
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    refine ⟨f (representative f w) y,?_⟩
    exact (h (representative f w) y).symm)
  rwa [card_image_of_injective _ hi, card_univ] at hh

end LogRank.TwinMinor
