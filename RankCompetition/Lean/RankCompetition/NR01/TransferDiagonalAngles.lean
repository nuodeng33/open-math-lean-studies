module

public import RankCompetition.NR01.TransferWedgeOrder

/-! A crossing of row-to-column diagonals strictly favors the
crossing product. Split each slack into two shifted chord
factors and use the same sine determinant for both. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Diagonals
open Odd.Gon

variable {n : ℕ}

def shifted (x y : Fin n) := sin ((ray y - ray x)/2 - theta n)

lemma factor (x y : Fin n) : slack n x y = 2*chord x y * shifted x y := by
  let a := (ray y - ray x)/2
  let b := a - theta n
  have h₁ : a-b = theta n := by unfold b;ring
  have h₂ : a+b = ray y - ray x - theta n := by unfold b a;ring
  rw [(incident_angles x y).2]
  change _ = 2*sin a * sin b
  calc
    _ = cos (a-b) - cos (a+b) := by rw [h₁,h₂]
    _ = _ := by rw [cos_sub,cos_add];ring

lemma sine_det (x y z w : ℝ) :
    sin (z-x)*sin (w-y) - sin (w-x)*sin (z-y) = sin (y-x)*sin (w-z) := by
  simp only [sin_sub]
  ring

lemma chord_det (x y z w : Fin n) :
    chord x z * chord y w - chord x w * chord y z = chord x y * chord z w := by
  simp only [chord,sub_div]
  exact sine_det _ _ _ _

lemma shifted_det (x y z w : Fin n) :
    shifted x z * shifted y w - shifted x w * shifted y z = chord x y * chord z w := by
  have h (i j : Fin n) :
      shifted i j = sin (ray j/2-(ray i/2+theta n)) := by
    rw [shifted,sub_div,sub_add_eq_sub_sub]
  rw [h,h,h,h,sine_det,add_sub_add_right_eq_sub]
  simp only [chord,sub_div]

lemma expansion (x y z w : Fin n) :
    slack n x z * slack n y w - slack n x w * slack n y z =
      4*(chord x y * chord z w) *
        (shifted x z * shifted y w + chord x w * chord y z) := by
  rw [factor,factor,factor,factor]
  linear_combination 4 * shifted x z * shifted y w * chord_det x y z w +
    4 * chord x w * chord y z * shifted_det x y z w

lemma shifted_sign {x y : Fin n} (h : 0 < slack n x y) :
    (x < y → 0 < shifted x y) ∧ (y < x → shifted x y < 0) := by
  rw [factor] at h
  constructor
  · exact fun he => pos_of_mul_pos_right h (mul_nonneg zero_le_two (chord_positive he).le)
  intro he
  rw [chord_skew,mul_neg,neg_mul,neg_pos] at h
  exact neg_of_mul_neg_right h (mul_nonneg zero_le_two (chord_positive he).le)

def Cross (x y z w : Fin n) :=
  (x < y ∧ y < z ∧ z < w) ∨ (z < w ∧ w < x ∧ x < y) ∨
    (x < w ∧ w < z ∧ z < y) ∨ (w < x ∧ x < y ∧ y < z)

theorem crossing (x y z w : Fin n) (h₁ : 0 < slack n x z) (h₂ : 0 < slack n y w)
    (h : Cross x y z w) :
    slack n x w * slack n y z < slack n x z * slack n y w := by
  have hp (a b : Fin n) (h : a < b) : 0 < chord a b := chord_positive h
  have hn (a b : Fin n) (h : b < a) : chord a b < 0 := by
    rw [chord_skew]
    exact neg_neg_of_pos (chord_positive h)
  rw [← sub_pos,expansion,mul_assoc]
  apply mul_pos (by norm_num)
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact mul_pos (mul_pos (hp _ _ a) (hp _ _ c))
      (add_pos (mul_pos ((shifted_sign h₁).1 (a.trans b)) ((shifted_sign h₂).1 (b.trans c)))
        (mul_pos (hp _ _ (a.trans (b.trans c))) (hp _ _ b)))
  · exact mul_pos (mul_pos (hp _ _ c) (hp _ _ a))
      (add_pos (mul_pos_of_neg_of_neg ((shifted_sign h₁).2 (a.trans b))
        ((shifted_sign h₂).2 (b.trans c)))
        (mul_pos_of_neg_of_neg (hn _ _ b) (hn _ _ (a.trans (b.trans c)))))
  · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (hp _ _ (a.trans (b.trans c))) (hn _ _ b))
      (add_neg (mul_neg_of_pos_of_neg ((shifted_sign h₁).1 (a.trans b))
        ((shifted_sign h₂).2 (b.trans c)))
        (mul_neg_of_pos_of_neg (hp _ _ a) (hn _ _ c)))
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (hp _ _ b) (hn _ _ (a.trans (b.trans c))))
    (add_neg (mul_neg_of_pos_of_neg ((shifted_sign h₁).1 (b.trans c))
      ((shifted_sign h₂).2 (a.trans b)))
      (mul_neg_of_neg_of_pos (hn _ _ a) (hp _ _ c)))

end RankCompetition.NR01.Transfer.Diagonals
