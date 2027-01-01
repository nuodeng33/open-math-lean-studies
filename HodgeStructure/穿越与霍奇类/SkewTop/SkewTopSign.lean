import SkewTopDecompose

namespace SkewTop

open Equiv Equiv.Perm
variable {n : ℕ}
open Module
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Form V}

def slot (w : Fin n → Bool → V) (a : Sites n) := w a.1 a.2

def value (B : Form V) (z : Sites n → V) (σ : Perm (Sites n)) :=
   signed σ * ∏ i, B (z (σ (i,false))) (z (σ (i,true)))

theorem paired {w : Fin n → Bool → V} (hw : Standard B w) (r : Recipe n) :
    value B (slot w) (wire r) = 1 := by
  unfold value
  have h : (∏ i, B (slot w (wire r (i,false))) (slot w (wire r (i,true)))) =
      signed (wire r) := by
    rw [word_weight]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [slot, route]
    rw [hw]
    simp
  rw [h, signed_square]

theorem separated {w : Fin n → Bool → V} (hw : Standard B w) {σ : Perm (Sites n)}
    (h : ¬ together σ) : value B (slot w) σ = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  have he : B (slot w (σ (i,false))) (slot w (σ (i,true))) = 0 := by
    unfold slot
    rw [hw, ite_eq_right hi]
  unfold value
  rw [Finset.prod_eq_zero (Finset.mem_univ i) he, mul_zero]

end SkewTop
