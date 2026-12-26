import RankBridge
noncomputable section
set_option linter.unusedSimpArgs false
open Polynomial Set Filter MF25.DoubleOrbit.Chart MF25.ChapterSix.HistoryJets
open scoped Topology
namespace MF25.ChapterSix.OpenRanks.Tilt32
def key : Nat → Nat → Nat → Key
  | 1, 0, 0 => (1, some 0)
  | 1, 1, 0 => (2, some 1)
  | 2, 0, 0 => (3, some 2)
  | 2, 0, 1 => (4, some 3)
  | 2, 1, 0 => (1, some 4)
  | 2, 1, 1 => (2, some 5)
  | 3, 0, 0 => (3, some 6)
  | 3, 0, 1 => (3, some 7)
  | 3, 0, 2 => (3, some 8)
  | 3, 1, 0 => (1, some 9)
  | 3, 1, 1 => (5, some 10)
  | 4, 0, 0 => (4, some 11)
  | 4, 0, 1 => (4, some 12)
  | 4, 0, 2 => (2, some 13)
  | 4, 0, 4 => (1, some 14)
  | 4, 1, 0 => (2, some 15)
  | 4, 1, 1 => (1, some 16)
  | 5, 0, 0 => (4, some 17)
  | 5, 0, 1 => (1, some 18)
  | 5, 0, 2 => (3, some 19)
  | 5, 0, 4 => (5, some 20)
  | 5, 0, 6 => (4, some 21)
  | 5, 1, 0 => (4, some 22)
  | 5, 1, 1 => (5, some 23)
  | 5, 1, 2 => (1, some 24)
  | 5, 1, 4 => (4, some 25)
  | 5, 1, 6 => (5, some 26)
  | 6, 0, 0 => (3, some 27)
  | 6, 0, 1 => (4, some 28)
  | 6, 0, 2 => (4, some 29)
  | 6, 0, 4 => (3, some 30)
  | 6, 0, 6 => (5, some 31)
  | 6, 0, 8 => (3, some 32)
  | 6, 1, 0 => (1, some 33)
  | 6, 1, 1 => (5, some 34)
  | 6, 1, 2 => (3, some 35)
  | 6, 1, 4 => (2, some 36)
  | 6, 1, 6 => (2, some 37)
  | 6, 1, 8 => (5, some 38)
  | 7, 0, 0 => (1, some 39)
  | 7, 0, 1 => (2, some 40)
  | 7, 0, 2 => (4, some 41)
  | 7, 0, 4 => (3, some 42)
  | 7, 0, 6 => (2, some 43)
  | 7, 0, 8 => (4, some 44)
  | 7, 1, 0 => (5, some 45)
  | 7, 1, 1 => (3, some 46)
  | 7, 1, 2 => (3, some 47)
  | 7, 1, 4 => (1, some 48)
  | 7, 1, 6 => (4, some 49)
  | 7, 1, 8 => (2, some 50)
  | 8, 0, 0 => (2, none)
  | 8, 0, 1 => (2, none)
  | 8, 0, 2 => (2, none)
  | 8, 0, 4 => (1, some 51)
  | 8, 0, 6 => (2, some 52)
  | 8, 0, 8 => (4, some 53)
  | 8, 0, 16 => (1, some 54)
  | 8, 0, 24 => (4, some 55)
  | 8, 1, 0 => (2, none)
  | 8, 1, 1 => (4, none)
  | 8, 1, 2 => (3, none)
  | 8, 1, 4 => (1, none)
  | 8, 1, 6 => (3, none)
  | 8, 1, 8 => (4, none)
  | 8, 1, 16 => (1, none)
  | 9, 0, 0 => (3, none)
  | 9, 0, 1 => (4, none)
  | 9, 0, 2 => (2, none)
  | 9, 0, 4 => (5, none)
  | 9, 0, 6 => (5, none)
  | 9, 0, 8 => (4, none)
  | 9, 0, 16 => (1, none)
  | 9, 0, 24 => (3, none)
  | 9, 0, 32 => (5, none)
  | 9, 0, 56 => (5, some 56)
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
def t_p6 : Term 57 := ((t_quart + ((((entry (key 3 0 0)) * (.lit (1 : ℤ))) + ((entry (key 3 0 1)) * Term.x)) + ((entry (key 3 0 2)) * t_quad))) * (t_quad + (((entry (key 3 1 0)) * (.lit (1 : ℤ))) + ((entry (key 3 1 1)) * Term.x))))
theorem bridge_p6 (x : ℝ) (z : E) : t_p6.ev x z = (MF25.ChapterSix.HistoryJets.Tilt32.p6 (param z)).eval x := by
  simp only [t_p6, MF25.ChapterSix.HistoryJets.Tilt32.p6, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart]
def t_p8 : Term 57 := ((t_p6 + (((((entry (key 4 0 0)) * (.lit (1 : ℤ))) + ((entry (key 4 0 1)) * Term.x)) + ((entry (key 4 0 2)) * t_quad)) + ((entry (key 4 0 4)) * t_quart))) * (t_quad + (((entry (key 4 1 0)) * (.lit (1 : ℤ))) + ((entry (key 4 1 1)) * Term.x))))
theorem bridge_p8 (x : ℝ) (z : E) : t_p8.ev x z = (MF25.ChapterSix.HistoryJets.Tilt32.p8 (param z)).eval x := by
  simp only [t_p8, MF25.ChapterSix.HistoryJets.Tilt32.p8, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart, bridge_p6]
def t_p16 : Term 57 := ((t_p8 + ((((((entry (key 5 0 0)) * (.lit (1 : ℤ))) + ((entry (key 5 0 1)) * Term.x)) + ((entry (key 5 0 2)) * t_quad)) + ((entry (key 5 0 4)) * t_quart)) + ((entry (key 5 0 6)) * t_p6))) * (t_p8 + ((((((entry (key 5 1 0)) * (.lit (1 : ℤ))) + ((entry (key 5 1 1)) * Term.x)) + ((entry (key 5 1 2)) * t_quad)) + ((entry (key 5 1 4)) * t_quart)) + ((entry (key 5 1 6)) * t_p6))))
theorem bridge_p16 (x : ℝ) (z : E) : t_p16.ev x z = (MF25.ChapterSix.HistoryJets.Tilt32.p16 (param z)).eval x := by
  simp only [t_p16, MF25.ChapterSix.HistoryJets.Tilt32.p16, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart, bridge_p6, bridge_p8]
def t_p32 : Term 57 := ((t_p16 + (((((((entry (key 6 0 0)) * (.lit (1 : ℤ))) + ((entry (key 6 0 1)) * Term.x)) + ((entry (key 6 0 2)) * t_quad)) + ((entry (key 6 0 4)) * t_quart)) + ((entry (key 6 0 6)) * t_p6)) + ((entry (key 6 0 8)) * t_p8))) * (t_p16 + (((((((entry (key 6 1 0)) * (.lit (1 : ℤ))) + ((entry (key 6 1 1)) * Term.x)) + ((entry (key 6 1 2)) * t_quad)) + ((entry (key 6 1 4)) * t_quart)) + ((entry (key 6 1 6)) * t_p6)) + ((entry (key 6 1 8)) * t_p8))))
theorem bridge_p32 (x : ℝ) (z : E) : t_p32.ev x z = (MF25.ChapterSix.HistoryJets.Tilt32.p32 (param z)).eval x := by
  simp only [t_p32, MF25.ChapterSix.HistoryJets.Tilt32.p32, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart, bridge_p6, bridge_p8, bridge_p16]
def t_p24 : Term 57 := (((t_p16 + (((((((entry (key 7 0 0)) * (.lit (1 : ℤ))) + ((entry (key 7 0 1)) * Term.x)) + ((entry (key 7 0 2)) * t_quad)) + ((entry (key 7 0 4)) * t_quart)) + ((entry (key 7 0 6)) * t_p6)) + ((entry (key 7 0 8)) * t_p8))) * (t_p16 + (((((((entry (key 7 1 0)) * (.lit (1 : ℤ))) + ((entry (key 7 1 1)) * Term.x)) + ((entry (key 7 1 2)) * t_quad)) + ((entry (key 7 1 4)) * t_quart)) + ((entry (key 7 1 6)) * t_p6)) + ((entry (key 7 1 8)) * t_p8)))) - t_p32)
theorem bridge_p24 (x : ℝ) (z : E) : t_p24.ev x z = (MF25.ChapterSix.HistoryJets.Tilt32.p24 (param z)).eval x := by
  simp only [t_p24, MF25.ChapterSix.HistoryJets.Tilt32.p24, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart, bridge_p6, bridge_p8, bridge_p16, bridge_p32]
def t_p56 : Term 57 := ((t_p32 + (((((((((entry (key 8 0 0)) * (.lit (1 : ℤ))) + ((entry (key 8 0 1)) * Term.x)) + ((entry (key 8 0 2)) * t_quad)) + ((entry (key 8 0 4)) * t_quart)) + ((entry (key 8 0 6)) * t_p6)) + ((entry (key 8 0 8)) * t_p8)) + ((entry (key 8 0 16)) * t_p16)) + ((entry (key 8 0 24)) * t_p24))) * (t_p24 + ((((((((entry (key 8 1 0)) * (.lit (1 : ℤ))) + ((entry (key 8 1 1)) * Term.x)) + ((entry (key 8 1 2)) * t_quad)) + ((entry (key 8 1 4)) * t_quart)) + ((entry (key 8 1 6)) * t_p6)) + ((entry (key 8 1 8)) * t_p8)) + ((entry (key 8 1 16)) * t_p16))))
theorem bridge_p56 (x : ℝ) (z : E) : t_p56.ev x z = (MF25.ChapterSix.HistoryJets.Tilt32.p56 (param z)).eval x := by
  simp only [t_p56, MF25.ChapterSix.HistoryJets.Tilt32.p56, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart, bridge_p6, bridge_p8, bridge_p16, bridge_p32, bridge_p24]
def t_output : Term 57 := (((((((((((entry (key 9 0 0)) * (.lit (1 : ℤ))) + ((entry (key 9 0 1)) * Term.x)) + ((entry (key 9 0 2)) * t_quad)) + ((entry (key 9 0 4)) * t_quart)) + ((entry (key 9 0 6)) * t_p6)) + ((entry (key 9 0 8)) * t_p8)) + ((entry (key 9 0 16)) * t_p16)) + ((entry (key 9 0 24)) * t_p24)) + ((entry (key 9 0 32)) * t_p32)) + ((entry (key 9 0 56)) * t_p56))
theorem bridge_output (x : ℝ) (z : E) : t_output.ev x z = (MF25.ChapterSix.HistoryJets.Tilt32.output (param z)).eval x := by
  simp only [t_output, MF25.ChapterSix.HistoryJets.Tilt32.output, ev_add, ev_mul, ev_sub, ev_x, ev_num, ev_lit, Int.cast_one, entry_eq, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, param, bridge_quad, bridge_quart, bridge_p6, bridge_p8, bridge_p16, bridge_p32, bridge_p24, bridge_p56]
theorem coefficients_open {T : Set E} (h : chart t_output '' T ∈ 𝓝 (chart t_output 0)) :
    (fun z => coords 57 (HistoryJets.Tilt32.output (param z))) '' T ∈ 𝓝 (coords 57 (HistoryJets.Tilt32.output (param 0))) :=
  physical_open _ _ (fun z x => bridge_output x z) (fun z => HistoryJets.Tilt32.capoutput (param z)) h
#print axioms coefficients_open
end MF25.ChapterSix.OpenRanks.Tilt32
