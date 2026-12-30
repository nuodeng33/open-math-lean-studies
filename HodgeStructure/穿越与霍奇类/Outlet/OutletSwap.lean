import RulingBranches
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {X V : Type*} [Fintype X] [DecidableEq X] {g : (X → V) → ℚ}

def ChangesSign (g : (X → V) → ℚ) :=
  ∀ (i j : X), i ≠ j → ∀ w, g (w ∘ Equiv.swap i j) = -g w

theorem changes_perm (h : ChangesSign g) (σ : Equiv.Perm X) (w : X → V) :
    g (w ∘ σ) = (↑(Equiv.Perm.sign σ : ℤ) : ℚ) * g w := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap f i j hn ih =>
    rw [Equiv.Perm.coe_mul,← Function.comp_assoc,h i j hn,ih,
      Equiv.Perm.sign_mul,Equiv.Perm.sign_swap hn]
    simp

omit [Fintype X] in
theorem injective_word (h : ChangesSign g) {w : X → V} (hn : g w ≠ 0) :
    Function.Injective w := by
  intro a b he
  by_contra hb
  have hm : w ∘ Equiv.swap a b = w := by
    ext i
    by_cases hi : i = a
    · simpa [hi] using he.symm
    by_cases hj : i = b
    · simpa [hj] using he
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have ha := h a b hb w
  rw [hm] at ha
  exact hn (by linarith)

theorem fit [Fintype V] (h : ChangesSign g) {w : X → V} (hn : g w ≠ 0) :
    Fintype.card X ≤ Fintype.card V :=
  Fintype.card_le_of_injective _ (injective_word h hn)

theorem top_word [Fintype V] (h : ChangesSign g) (e : X ≃ V) (w : X → V) :
    g w = (delta e w : ℚ) * g e := by
  by_cases hi : Function.Injective w
  · have hw := (Fintype.bijective_iff_injective_and_card w).mpr ⟨hi,Fintype.card_congr e⟩
    let σ := (Equiv.ofBijective w hw).trans e.symm
    have hh : w = e ∘ σ := by ext x; simp [σ]
    rw [hh,delta_basis,changes_perm h]
  have hv : g w = 0 := by_contra fun hn => hi (injective_word h hn)
  have hz : delta e w = 0 := by
    by_contra hn
    obtain ⟨σ,rfl⟩ := delta_perm e hn
    exact hi (e.injective.comp σ.injective)
  rw [hv,hz,Int.cast_zero,zero_mul]

end
end RulingTrace
