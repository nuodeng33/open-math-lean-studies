import RankBridge
noncomputable section
set_option linter.unusedSimpArgs false
open Polynomial Set Filter MF25.DoubleOrbit.Chart MF25.ChapterSix.HistoryJets
open scoped Topology
namespace MF25.ChapterSix.OpenRanks.Path22
def key : Nat → Nat → Nat → Key
  | 1, 0, 0 => (5, some 0)
  | 1, 1, 0 => (1, some 1)
  | 2, 0, 0 => (3, some 2)
  | 2, 0, 1 => (1, some 3)
  | 2, 1, 0 => (1, some 4)
  | 2, 1, 1 => (2, some 5)
  | 3, 0, 0 => (3, some 6)
  | 3, 0, 1 => (5, some 7)
  | 3, 0, 2 => (4, some 8)
  | 3, 1, 0 => (3, some 9)
  | 3, 1, 1 => (4, some 10)
  | 3, 1, 2 => (2, some 11)
  | 4, 0, 0 => (1, some 12)
  | 4, 0, 1 => (3, some 13)
  | 4, 0, 2 => (3, some 14)
  | 4, 0, 4 => (4, some 15)
  | 4, 1, 0 => (1, some 16)
  | 4, 1, 1 => (1, some 17)
  | 4, 1, 2 => (2, some 18)
  | 4, 1, 4 => (5, some 19)
  | 5, 0, 0 => (5, some 20)
  | 5, 0, 1 => (2, some 21)
  | 5, 0, 2 => (2, some 22)
  | 5, 0, 4 => (2, some 23)
  | 5, 0, 8 => (5, some 24)
  | 5, 1, 0 => (4, some 25)
  | 5, 1, 1 => (4, some 26)
  | 5, 1, 2 => (5, some 27)
  | 5, 1, 4 => (1, some 28)
  | 6, 0, 0 => (2, some 29)
  | 6, 0, 1 => (5, some 30)
  | 6, 0, 2 => (2, some 31)
  | 6, 0, 4 => (4, some 32)
  | 6, 0, 8 => (2, some 33)
  | 6, 0, 16 => (2, some 34)
  | 6, 1, 0 => (5, some 35)
  | 6, 1, 1 => (1, some 36)
  | 6, 1, 2 => (4, some 37)
  | 6, 1, 4 => (3, some 38)
  | 6, 1, 8 => (1, some 39)
  | 6, 1, 16 => (5, some 40)
  | 7, 0, 0 => (4, some 41)
  | 7, 0, 1 => (2, some 42)
  | 7, 0, 2 => (2, some 43)
  | 7, 0, 4 => (1, some 44)
  | 7, 0, 8 => (3, some 45)
  | 7, 0, 16 => (4, some 46)
  | 7, 1, 0 => (5, some 47)
  | 7, 1, 1 => (1, some 48)
  | 7, 1, 2 => (4, some 49)
  | 7, 1, 4 => (2, some 50)
  | 8, 0, 0 => (4, some 51)
  | 8, 0, 1 => (4, none)
  | 8, 0, 2 => (3, some 52)
  | 8, 0, 4 => (1, some 53)
  | 8, 0, 8 => (1, none)
  | 8, 0, 16 => (4, none)
  | 8, 0, 24 => (5, some 54)
  | 8, 1, 0 => (2, none)
  | 8, 1, 1 => (2, none)
  | 8, 1, 2 => (4, none)
  | 8, 1, 4 => (2, none)
  | 8, 1, 8 => (4, none)
  | 8, 1, 16 => (3, none)
  | 8, 1, 24 => (4, none)
  | 9, 0, 0 => (4, none)
  | 9, 0, 1 => (2, none)
  | 9, 0, 2 => (3, none)
  | 9, 0, 4 => (3, none)
  | 9, 0, 8 => (3, none)
  | 9, 0, 16 => (2, none)
  | 9, 0, 24 => (5, none)
  | 9, 0, 28 => (2, none)
  | 9, 0, 48 => (3, some 55)
  | 9, 0, 56 => (4, some 56)
  | _,_,_ => (0,none)
def param (z : E) : Params := fun g f d => realEntry (key g f d) z
def t_quad : Term 57 := ((Term.x + (entry (key 1 0 0))) * (Term.x + (entry (key 1 1 0))))
theorem bridge_quad (x : ℝ) (z : E) : t_quad.ev x z = (MF25.ChapterSix.HistoryJets.quad (param z)).eval x := by
  simp only [t_quad, MF25.ChapterSix.HistoryJets.quad, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param]
def t_aff0 : Term 57 := ((entry (key 2 0 0)) + ((entry (key 2 0 1)) * Term.x))
theorem bridge_aff0 (x : ℝ) (z : E) : t_aff0.ev x z = (MF25.ChapterSix.HistoryJets.affine (param z) 0).eval x := by
  simp only [t_aff0, MF25.ChapterSix.HistoryJets.affine, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param]
def t_aff1 : Term 57 := ((entry (key 2 1 0)) + ((entry (key 2 1 1)) * Term.x))
theorem bridge_aff1 (x : ℝ) (z : E) : t_aff1.ev x z = (MF25.ChapterSix.HistoryJets.affine (param z) 1).eval x := by
  simp only [t_aff1, MF25.ChapterSix.HistoryJets.affine, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param]
def t_quart : Term 57 := ((t_quad + t_aff0) * (t_quad + t_aff1))
theorem bridge_quart (x : ℝ) (z : E) : t_quart.ev x z = (MF25.ChapterSix.HistoryJets.quart (param z)).eval x := by
  simp only [t_quart, MF25.ChapterSix.HistoryJets.quart, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_aff0, bridge_aff1]
def t_l3 : Term 57 := ((((entry (key 3 0 0)) * (.lit (1 : ℤ))) + ((entry (key 3 0 1)) * Term.x)) + ((entry (key 3 0 2)) * t_quad))
theorem bridge_l3 (x : ℝ) (z : E) : t_l3.ev x z = (MF25.ChapterSix.HistoryJets.Path22.l3 (param z)).eval x := by
  simp only [t_l3, MF25.ChapterSix.HistoryJets.Path22.l3, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad]
def t_r3 : Term 57 := ((((entry (key 3 1 0)) * (.lit (1 : ℤ))) + ((entry (key 3 1 1)) * Term.x)) + ((entry (key 3 1 2)) * t_quad))
theorem bridge_r3 (x : ℝ) (z : E) : t_r3.ev x z = (MF25.ChapterSix.HistoryJets.Path22.r3 (param z)).eval x := by
  simp only [t_r3, MF25.ChapterSix.HistoryJets.Path22.r3, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad]
def t_p8 : Term 57 := ((t_quart + t_l3) * (t_quart + t_r3))
theorem bridge_p8 (x : ℝ) (z : E) : t_p8.ev x z = (MF25.ChapterSix.HistoryJets.Path22.p8 (param z)).eval x := by
  simp only [t_p8, MF25.ChapterSix.HistoryJets.Path22.p8, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quart, bridge_l3, bridge_r3]
def t_l4 : Term 57 := (((((entry (key 4 0 0)) * (.lit (1 : ℤ))) + ((entry (key 4 0 1)) * Term.x)) + ((entry (key 4 0 2)) * t_quad)) + ((entry (key 4 0 4)) * t_quart))
theorem bridge_l4 (x : ℝ) (z : E) : t_l4.ev x z = (MF25.ChapterSix.HistoryJets.Path22.l4 (param z)).eval x := by
  simp only [t_l4, MF25.ChapterSix.HistoryJets.Path22.l4, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart]
def t_r4 : Term 57 := (((((entry (key 4 1 0)) * (.lit (1 : ℤ))) + ((entry (key 4 1 1)) * Term.x)) + ((entry (key 4 1 2)) * t_quad)) + ((entry (key 4 1 4)) * t_quart))
theorem bridge_r4 (x : ℝ) (z : E) : t_r4.ev x z = (MF25.ChapterSix.HistoryJets.Path22.r4 (param z)).eval x := by
  simp only [t_r4, MF25.ChapterSix.HistoryJets.Path22.r4, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart]
def t_p16 : Term 57 := ((t_p8 + t_l4) * (t_p8 + t_r4))
theorem bridge_p16 (x : ℝ) (z : E) : t_p16.ev x z = (MF25.ChapterSix.HistoryJets.Path22.p16 (param z)).eval x := by
  simp only [t_p16, MF25.ChapterSix.HistoryJets.Path22.p16, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_p8, bridge_l4, bridge_r4]
def t_l5 : Term 57 := ((((((entry (key 5 0 0)) * (.lit (1 : ℤ))) + ((entry (key 5 0 1)) * Term.x)) + ((entry (key 5 0 2)) * t_quad)) + ((entry (key 5 0 4)) * t_quart)) + ((entry (key 5 0 8)) * t_p8))
theorem bridge_l5 (x : ℝ) (z : E) : t_l5.ev x z = (MF25.ChapterSix.HistoryJets.Path22.l5 (param z)).eval x := by
  simp only [t_l5, MF25.ChapterSix.HistoryJets.Path22.l5, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart, bridge_p8]
def t_r5 : Term 57 := (((((entry (key 5 1 0)) * (.lit (1 : ℤ))) + ((entry (key 5 1 1)) * Term.x)) + ((entry (key 5 1 2)) * t_quad)) + ((entry (key 5 1 4)) * t_quart))
theorem bridge_r5 (x : ℝ) (z : E) : t_r5.ev x z = (MF25.ChapterSix.HistoryJets.Path22.r5 (param z)).eval x := by
  simp only [t_r5, MF25.ChapterSix.HistoryJets.Path22.r5, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart]
def t_p24 : Term 57 := ((t_p16 + t_l5) * (t_p8 + t_r5))
theorem bridge_p24 (x : ℝ) (z : E) : t_p24.ev x z = (MF25.ChapterSix.HistoryJets.Path22.p24 (param z)).eval x := by
  simp only [t_p24, MF25.ChapterSix.HistoryJets.Path22.p24, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_p8, bridge_p16, bridge_l5, bridge_r5]
def t_l6 : Term 57 := (((((((entry (key 6 0 0)) * (.lit (1 : ℤ))) + ((entry (key 6 0 1)) * Term.x)) + ((entry (key 6 0 2)) * t_quad)) + ((entry (key 6 0 4)) * t_quart)) + ((entry (key 6 0 8)) * t_p8)) + ((entry (key 6 0 16)) * t_p16))
theorem bridge_l6 (x : ℝ) (z : E) : t_l6.ev x z = (MF25.ChapterSix.HistoryJets.Path22.l6 (param z)).eval x := by
  simp only [t_l6, MF25.ChapterSix.HistoryJets.Path22.l6, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart, bridge_p8, bridge_p16]
def t_r6 : Term 57 := (((((((entry (key 6 1 0)) * (.lit (1 : ℤ))) + ((entry (key 6 1 1)) * Term.x)) + ((entry (key 6 1 2)) * t_quad)) + ((entry (key 6 1 4)) * t_quart)) + ((entry (key 6 1 8)) * t_p8)) + ((entry (key 6 1 16)) * t_p16))
theorem bridge_r6 (x : ℝ) (z : E) : t_r6.ev x z = (MF25.ChapterSix.HistoryJets.Path22.r6 (param z)).eval x := by
  simp only [t_r6, MF25.ChapterSix.HistoryJets.Path22.r6, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart, bridge_p8, bridge_p16]
def t_p48 : Term 57 := ((t_p24 + t_l6) * (t_p24 + t_r6))
theorem bridge_p48 (x : ℝ) (z : E) : t_p48.ev x z = (MF25.ChapterSix.HistoryJets.Path22.p48 (param z)).eval x := by
  simp only [t_p48, MF25.ChapterSix.HistoryJets.Path22.p48, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_p24, bridge_l6, bridge_r6]
def t_l7 : Term 57 := (((((((entry (key 7 0 0)) * (.lit (1 : ℤ))) + ((entry (key 7 0 1)) * Term.x)) + ((entry (key 7 0 2)) * t_quad)) + ((entry (key 7 0 4)) * t_quart)) + ((entry (key 7 0 8)) * t_p8)) + ((entry (key 7 0 16)) * t_p16))
theorem bridge_l7 (x : ℝ) (z : E) : t_l7.ev x z = (MF25.ChapterSix.HistoryJets.Path22.l7 (param z)).eval x := by
  simp only [t_l7, MF25.ChapterSix.HistoryJets.Path22.l7, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart, bridge_p8, bridge_p16]
def t_r7 : Term 57 := (((((((entry (key 7 1 0)) * (.lit (1 : ℤ))) + ((entry (key 7 1 1)) * Term.x)) + ((entry (key 7 1 2)) * t_quad)) + ((entry (key 7 1 4)) * t_quart)) + (((((entry (key 6 0 8)) + (entry (key 6 1 8))) - (entry (key 7 0 8))) + (((entry (key 6 0 16)) * (entry (key 6 1 16))) - ((entry (key 7 0 16)) * (((entry (key 6 0 16)) + (entry (key 6 1 16))) - (entry (key 7 0 16)))))) * t_p8)) + ((((entry (key 6 0 16)) + (entry (key 6 1 16))) - (entry (key 7 0 16))) * t_p16))
theorem bridge_r7 (x : ℝ) (z : E) : t_r7.ev x z = (MF25.ChapterSix.HistoryJets.Path22.r7 (param z)).eval x := by
  simp only [t_r7, MF25.ChapterSix.HistoryJets.Path22.r7, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart, bridge_p8, bridge_p16]
def t_p28 : Term 57 := (((t_p24 + t_l7) * (t_p24 + t_r7)) - t_p48)
theorem bridge_p28 (x : ℝ) (z : E) : t_p28.ev x z = (MF25.ChapterSix.HistoryJets.Path22.p28 (param z)).eval x := by
  simp only [t_p28, MF25.ChapterSix.HistoryJets.Path22.p28, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_p24, bridge_p48, bridge_l7, bridge_r7]
def t_l8 : Term 57 := ((((((((entry (key 8 0 0)) * (.lit (1 : ℤ))) + ((entry (key 8 0 1)) * Term.x)) + ((entry (key 8 0 2)) * t_quad)) + ((entry (key 8 0 4)) * t_quart)) + ((entry (key 8 0 8)) * t_p8)) + ((entry (key 8 0 16)) * t_p16)) + ((entry (key 8 0 24)) * t_p24))
theorem bridge_l8 (x : ℝ) (z : E) : t_l8.ev x z = (MF25.ChapterSix.HistoryJets.Path22.l8 (param z)).eval x := by
  simp only [t_l8, MF25.ChapterSix.HistoryJets.Path22.l8, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart, bridge_p8, bridge_p16, bridge_p24]
def t_r8 : Term 57 := ((((((((entry (key 8 1 0)) * (.lit (1 : ℤ))) + ((entry (key 8 1 1)) * Term.x)) + ((entry (key 8 1 2)) * t_quad)) + ((entry (key 8 1 4)) * t_quart)) + ((entry (key 8 1 8)) * t_p8)) + ((entry (key 8 1 16)) * t_p16)) + ((entry (key 8 1 24)) * t_p24))
theorem bridge_r8 (x : ℝ) (z : E) : t_r8.ev x z = (MF25.ChapterSix.HistoryJets.Path22.r8 (param z)).eval x := by
  simp only [t_r8, MF25.ChapterSix.HistoryJets.Path22.r8, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart, bridge_p8, bridge_p16, bridge_p24]
def t_p56 : Term 57 := ((t_p28 + t_l8) * (t_p28 + t_r8))
theorem bridge_p56 (x : ℝ) (z : E) : t_p56.ev x z = (MF25.ChapterSix.HistoryJets.Path22.p56 (param z)).eval x := by
  simp only [t_p56, MF25.ChapterSix.HistoryJets.Path22.p56, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_p28, bridge_l8, bridge_r8]
def t_output : Term 57 := (((((((((((entry (key 9 0 0)) * (.lit (1 : ℤ))) + ((entry (key 9 0 1)) * Term.x)) + ((entry (key 9 0 2)) * t_quad)) + ((entry (key 9 0 4)) * t_quart)) + ((entry (key 9 0 8)) * t_p8)) + ((entry (key 9 0 16)) * t_p16)) + ((entry (key 9 0 24)) * t_p24)) + ((entry (key 9 0 28)) * t_p28)) + ((entry (key 9 0 48)) * t_p48)) + ((entry (key 9 0 56)) * t_p56))
theorem bridge_output (x : ℝ) (z : E) : t_output.ev x z = (MF25.ChapterSix.HistoryJets.Path22.output (param z)).eval x := by
  simp only [t_output, MF25.ChapterSix.HistoryJets.Path22.output, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart, bridge_p8, bridge_p16, bridge_p24, bridge_p48, bridge_p28, bridge_p56]
theorem coefficients_open {T : Set E} (h : chart t_output '' T ∈ 𝓝 (chart t_output 0)) :
    (fun z => coords 57 (HistoryJets.Path22.output (param z))) '' T ∈ 𝓝 (coords 57 (HistoryJets.Path22.output (param 0))) :=
  physical_open _ _ (fun z x => bridge_output x z) (fun z => HistoryJets.Path22.capoutput (param z)) h
#print axioms coefficients_open
end MF25.ChapterSix.OpenRanks.Path22
