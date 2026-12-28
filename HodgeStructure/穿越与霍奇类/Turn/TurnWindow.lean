import TurnPass
import TurnPoly

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

open PowerSeries Block

variable {r m g n b N j : ℕ}

theorem freq_injective (r : ℕ) : Function.Injective (@freq r) := by
  intro i j e
  apply Fin.ext
  apply Nat.pow_right_injective (a := 2) (le_refl 2)
  change (2 : ℂ)^i.val = (2 : ℂ)^j.val at e
  exact_mod_cast e

/-- Use the same consecutive-order lemma on the actual block weights. -/
theorem cancel (v : Fin r → ℂ) (b : ℕ)
    (h : ∀ j < r, ∑ k, v k * (freq k)^(b+j) = 0) : ∀ i, v i = 0 := by
  let f := @freq r
  let S := univ.image f
  let w (z : ℂ) := ∑ k : Fin r, if z = f k then v k else 0
  have he (j : Fin r) : w (f j) = v j := by
    simp [w,f,(freq_injective r).eq_iff]
  have h0 : (0:ℂ) ∉ S := by
    intro e
    obtain ⟨k,_,hk⟩ := mem_image.mp e
    exact (pow_ne_zero k.val (show (2:ℂ) ≠ 0 by norm_num)) hk
  have hs : S.card = r := by
    unfold S
    rw [card_image_of_injective _ (freq_injective r),card_univ,Fintype.card_fin]
  have hv : ∀ j < S.card, (∑ z ∈ S, w z*z^(b+j)) = 0 := by
    intro j hj
    unfold S
    rw [sum_image (freq_injective r).injOn,← h j (by omega)]
    exact sum_congr rfl fun k _ => congrArg (· * f k ^ (b+j)) (he k)
  intro i
  exact (he i).symm.trans
    (OrderWindow.shifted_injective S h0 w b hv (f i) (mem_image_of_mem _ (mem_univ _)))

theorem identified (r : ℕ) (x y : Profile r) (b : ℕ)
    (h : ∀ j < r, signal x (b+j) = signal y (b+j)) : x = y := by
  have hz : ∀ j < r, ∑ k, (x.val k-y.val k)*(freq k)^(b+j) = 0 := by
    intro j hj
    simp_rw [sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (h j hj)
  exact Subtype.ext (funext fun i => sub_eq_zero.mp (cancel _ b hz i))

theorem last_signal (hr : 0 < r) (x : Profile r) (b : ℕ) :
    ∃ j < r, signal x (b+j) ≠ 0 := by
  by_contra! h
  let i : Fin r := ⟨0,hr⟩
  exact one_ne_zero ((x.property i rfl).symm.trans (cancel x.val b h i))

end SpectralMenu
end
