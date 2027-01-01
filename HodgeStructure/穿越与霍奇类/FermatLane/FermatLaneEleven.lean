import FermatLaneSum

namespace FermatLane

variable {R : Type*} [CommRing R]

variable (x0 x1 x2 x3 x4 : R)

local notation "A" => e1 x0 x1 x2 x3 x4
local notation "B" => e2 x0 x1 x2 x3 x4
local notation "C" => e3 x0 x1 x2 x3 x4
local notation "T" => e4 x0 x1 x2 x3 x4
local notation "X" => [x0,x1,x2,x3,x4]

theorem eleventh (he : e5 x0 x1 x2 x3 x4 = 1) :
    pSum 11 X = p11 A B C T := by
  have g1 := ps_1 x0 x1 x2 x3 x4
  have g2 := ps_2 x0 x1 x2 x3 x4
  have g3 := ps_3 x0 x1 x2 x3 x4
  have g4 := ps_4 x0 x1 x2 x3 x4
  have g5 := ps_5 x0 x1 x2 x3 x4 he
  have g6 : pSum 6 X = p6 A B C T := by
    have h := powers x0 x1 x2 x3 x4 he 1
    simp only [Nat.reduceAdd, g5, g4, g3, g2, g1] at h
    exact h
  have g7 : pSum 7 X = p7 A B C T := by
    have h := powers x0 x1 x2 x3 x4 he 2
    simp only [Nat.reduceAdd, g6, g5, g4, g3, g2] at h
    exact h
  have g8 : pSum 8 X = p8 A B C T := by
    have h := powers x0 x1 x2 x3 x4 he 3
    simp only [Nat.reduceAdd, g7, g6, g5, g4, g3] at h
    exact h
  have g9 : pSum 9 X = p9 A B C T := by
    have h := powers x0 x1 x2 x3 x4 he 4
    simp only [Nat.reduceAdd, g8, g7, g6, g5, g4] at h
    exact h
  have g10 : pSum 10 X = p10 A B C T := by
    have h := powers x0 x1 x2 x3 x4 he 5
    simp only [Nat.reduceAdd, g9, g8, g7, g6, g5] at h
    exact h
  have g11 : pSum 11 X = p11 A B C T := by
    have h := powers x0 x1 x2 x3 x4 he 6
    simp only [Nat.reduceAdd, g10, g9, g8, g7, g6] at h
    exact h
  exact g11

theorem affine_eq (he : e5 x0 x1 x2 x3 x4 = 1) (y : R) :
    y^2 + pSum 11 X = y^2 + (co2 A B C * T^2 + co1 A B C * T + co0 A B C) := by
  rw [eleventh x0 x1 x2 x3 x4 he, newton]

end FermatLane
