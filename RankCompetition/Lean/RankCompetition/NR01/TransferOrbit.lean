module

public import RankCompetition.NR01.TransferSigns

/-! The determinant of the two incident slacks measures the circular
order of three vertices. This gives information beyond a linear order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

open Odd.Gon

variable {n : ℕ} {x y z w : Fin n}

def Around (x y z : Fin n) :=
  x.val < y.val ∧ y.val < z.val ∨ y.val < z.val ∧ z.val < x.val ∨
    z.val < x.val ∧ x.val < y.val

lemma Around.rotate (h : Around x y z) : Around y z x := by
  unfold Around at *
  omega

lemma Around.reverse (h : Around x y z) : ¬Around x z y := by
  unfold Around at *
  omega

lemma Around.compose (h : Around x y z) (e : Around x z w) : Around y z w := by
  unfold Around at *
  omega

lemma around_cases (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) :
    Around x y z ∨ Around x z y := by
  unfold Around
  omega

def turn (x y z : Fin n) :=
  slack n (before x) y * slack n x z - slack n x y * slack n (before x) z

def chord (x y : Fin n) := sin ((ray y - ray x)/2)

lemma angle_identity (s t a : ℝ) :
    (cos a - cos (s+a)) * (cos a - cos (t-a)) -
      (cos a - cos (s-a)) * (cos a - cos (t+a)) =
    8*cos a*sin a*sin (s/2)*sin (t/2)*sin ((t-s)/2) := by
  have h₁ (v : ℝ) : cos v = 1 - 2 * sin (v/2)^2 := by
    convert Real.cos_two_mul_eq_one_sub (v/2) using 2
    ring
  have h₂ (v : ℝ) : sin v = 2*sin (v/2)*cos (v/2) := by
    convert Real.sin_two_mul (v/2) using 2
    ring
  rw [cos_add,cos_sub,cos_sub,cos_add,h₁ s,h₁ t,h₂ s,h₂ t,sub_div,sin_sub]
  ring

lemma turn_eq (x y z : Fin n) :
    turn x y z = 8*cos (theta n)*sin (theta n)*chord x y*chord x z*chord y z := by
  unfold turn chord
  rw [(incident_angles x y).1,(incident_angles x z).2,
      (incident_angles x y).2,(incident_angles x z).1,angle_identity,sub_sub_sub_cancel_right]

lemma turn_skew (x y z : Fin n) : turn x y z = -turn x z y := by unfold turn;ring

lemma chord_skew (x y : Fin n) : chord x y = -chord y x := by
  unfold chord
  rw [← neg_sub (ray x) (ray y),neg_div,sin_neg]

lemma turn_rotate (x y z : Fin n) : turn x y z = turn y z x := by
  rw [turn_eq,turn_eq,chord_skew y x,chord_skew z x]
  ring

lemma chord_positive (h : x.val < y.val) : 0 < chord x y := by
  have hp := positive_step (n := n) (by omega)
  have hx : (x.val:ℝ) < y.val := by exact_mod_cast h
  have hy : (y.val:ℝ) < n := by exact_mod_cast y.isLt
  have h₀ := Nat.cast_nonneg (α := ℝ) x.val
  unfold chord ray
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith [mul_lt_mul_of_pos_right hx hp]
  linarith [mul_lt_mul_of_pos_right hy hp, mul_nonneg h₀ hp.le,full_turn (n := n) (by omega)]

lemma Around.turn_pos (h : Around x y z) (hn : 3 ≤ n) : 0 < turn x y z := by
  have hh (a b c : Fin n) (ha : a.val < b.val) (hb : b.val < c.val) :
      0 < turn a b c := by
    rw [turn_eq]
    have hcos := Odd.Gon.cos_pos hn
    have hsin := Odd.Gon.sin_pos hn
    have h₁ := chord_positive ha
    have h₂ := chord_positive hb
    have h₃ := chord_positive (ha.trans hb)
    positivity
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact hh _ _ _ ha hb
  · rw [turn_rotate]
    exact hh _ _ _ ha hb
  rw [turn_rotate, turn_rotate y]
  exact hh _ _ _ ha hb

lemma around_of_turn (hn : 3 ≤ n) (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z)
    (h : 0 ≤ turn x y z) : Around x y z := by
  rcases around_cases h₁ h₂ h₃ with he | he
  · exact he
  have hp := he.turn_pos hn
  rw [turn_skew] at h
  linarith

end RankCompetition.NR01.Transfer
