module

public import AffineB.Map
public import StagesB.Grade

/-! The ordered chart respects the four weight classes. The seventh row
of D includes both products of distinct classes. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000

def color (i : Fin 31) : ℕ :=
  if i.val < 13 then 0 else if i.val < 21 then 1 else if i.val < 29 then 2 else 3

lemma color_lt (i : Fin 31) : color i < 4 := by
  unfold color
  split_ifs <;> decide

variable {R : Type} [CommRing R] (g : Grade R) {x : Labels R}

def Aligned (x : Labels R) := ∀ i, g.pure (color i) (x i)

lemma low {a b c d : R} (ha : g.pure 1 a) (hb : g.pure 2 b) (hc : g.pure 0 c)
    (hd : g.pure 0 d) : g.Good (lin4 a b c+C d) := by
  have a₁ := g.mono ha
  rw [pow_one] at a₁
  exact g.good_add (g.good_add (g.good_add a₁ (g.mono hb))
    (g.mono (g.period (i:=0) (j:=4) rfl hc))) (g.constant hd)

lemma good_octic (h : Aligned g x) : g.Good (octic x) := by
  rw [octic,add_assoc _ (lin4 ..)]
  refine g.good_add (g.good_add (g.good_add (g.good_add (g.high rfl) ?_) ?_) ?_) ?_
  · exact g.mono (g.period (i:=color 21) (j:=6) rfl (h 21))
  · exact g.mono (g.period (i:=color 13) (j:=5) rfl (h 13))
  · exact g.mono (h 29)
  exact low g (h 14) (h 22) (h 1) (h 0)

lemma good_seventh (h : Aligned g x) : g.pure 7 (seventh x) := by
  have he : g.pure 3 (x 21*x 13) := g.mul (h 21) (h 13)
  rw [seventh,mul_assoc (2:R),two_mul,sub_eq_add_neg]
  apply g.period (i:=3) (j:=7) rfl
  exact g.add (g.add (g.add (h 29) (g.mul (h 21) (h 15)))
    (g.mul (h 13) (h 23))) (g.neg (g.add he he))

lemma good_twelfth (h : Aligned g x) : g.Good (twelfth x) := by
  rw [twelfth,add_assoc _ (lin4 ..)]
  refine g.good_add ?_ (low g (h 17) (h 25) (h 3) (h 2))
  repeat' apply g.good_add
  · exact g.high rfl
  · exact g.mono (g.period (i:=color 23) (j:=10) rfl (h 23))
  · exact g.mono (g.period (i:=color 15) (j:=9) rfl (h 15))
  · exact g.mono (g.period (i:=color 4) (j:=8) rfl (h 4))
  · exact g.mono (good_seventh g h)
  · exact g.mono (g.period (i:=color 24) (j:=6) rfl (h 24))
  · exact g.mono (g.period (i:=color 16) (j:=5) rfl (h 16))
  exact g.mono (h 30)

theorem good_F (h : Aligned g x) : g.Good (F x) := by
  have a := good_octic g h
  have d := good_twelfth g h
  have u : g.Good (adj x) := low g (h 18) (h 26) (h 7) (h 6)
  have v : g.Good (term x) := low g (h 19) (h 27) (h 9) (h 8)
  have r : g.Good (AffineB.residual x) := low g (h 20) (h 28) (h 12) (h 11)
  have e := g.good_add (g.good_add d (g.good_mul (g.constant (h 5)) a)) u
  exact g.good_add (g.good_add (g.good_mul d (g.good_add (g.good_mul a e) v))
    (g.good_mul (g.constant (h 10)) a)) r

end
end MultiplicationBudget.StagesB
