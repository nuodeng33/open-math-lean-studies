module

public import LogRank.AbundantPrice

/-! After 8tl point tests no full pattern carries more than a 2^(-8l) fraction, but at least a 2^(-l-1) fraction of the labels is intact. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

theorem decay_pow (ht : 0 < t) (l : ℕ) :
    2^(8*l)*(t-1)^(8*t*l) ≤ t^(8*t*l) := by
  rw [show 8*t*l=t*(8*l) by ring,pow_mul (t-1) t (8*l),pow_mul t t (8*l),← mul_pow]
  exact Nat.pow_le_pow_left (decay ht) _

theorem survival_pow (ht : 0 < t) (l : ℕ) :
    (32*t)^(8*t*l) ≤ 2^l*(32*t-1)^(8*t*l) := by
  rw [pow_mul (32*t) (8*t) l,pow_mul (32*t-1) (8*t) l,← mul_pow]
  exact Nat.pow_le_pow_left (survival ht) _

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem Balanced.window (h : Balanced f (2^(8*l)) t) (ht : 0 < t)
    (he : 128*t*nnz E ≤ Fintype.card X*Fintype.card Y) :
    ∃ (U : Finset X) (V : Finset Y),
      U.card ≤ 8*t*l ∧ Fintype.card Y ≤ 2^(l+1)*V.card ∧
      (∀ i ∈ U, ∀ y ∈ V, E i y = 0) ∧
      ∀ y, 2^(8*l)*(group f U y).card ≤ Fintype.card Y := by
  obtain ⟨V₀,hv,hi⟩ := first he
  obtain ⟨U,V,hu,_,hw,hc,hn⟩ := h.run (Nat.two_pow_pos _) hi (8*t*l)
  refine ⟨U,V,hu,?_,hc,fun y => ?_⟩
  · have ha := hw.trans (Nat.mul_le_mul_right V.card (survival_pow ht l))
    rw [mul_comm (2^l),Nat.mul_assoc _ (2^l) V.card] at ha
    have hb := Nat.le_of_mul_le_mul_left ha
      (pow_pos (by omega : 0 < 32*t-1) (8*t*l))
    rw [pow_succ' 2 l,mul_assoc 2 (2^l)]
    exact hv.trans (Nat.mul_le_mul_left _ hb)
  rcases hn y with h₁|h₂
  · exact h₁
  have ha : 2^(8*l)*(t^(8*t*l)*(group f U y).card) ≤ t^(8*t*l)*Fintype.card Y :=
    (Nat.mul_le_mul_left (2^(8*l)) h₂).trans (by
    rw [← Nat.mul_assoc (2^(8*l)) _ (Fintype.card Y)]
    exact Nat.mul_le_mul_right _ (decay_pow ht l))
  rw [Nat.mul_left_comm (2^(8*l))] at ha
  exact Nat.le_of_mul_le_mul_left ha (pow_pos ht _)

end LogRank.Abundant
