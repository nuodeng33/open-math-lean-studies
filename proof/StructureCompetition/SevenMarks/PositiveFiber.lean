module

public import StructureCompetition.SevenMarks.InfinityFiber

/-!
# The sign of B suffices when the first square entry is positive

SEVEN-MARK-BOUND-CHECK.md §1. With A positive the first three rows
determine A,C,D′. The bottom right entry then determines B². Either
nonzero middle entry determines B itself.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable {s : Axes} {r : Six} {z w : Quad}

theorem square_first (hz : r = Q s z) :
    r 0 = z.a^2 ∧ r 1 = 2*z.a*z.c ∧ r 2 = 2*z.a*z.d := by
  rw [hz,six_Q]
  simp

theorem square_last (hz : r = Q s z) :
    r 3 = 2*z.b*z.c-s.1*z.b^2 ∧ r 4 = 2*z.b*z.d-s.2.1*z.b^2 ∧
      r 5 = 2*z.c*z.d-s.2.2*z.b^2 := by
  rw [hz,six_Q]
  simp

theorem positive_a (hp : 0 < r 0) (hz : r = Q s z) (ho : oriented z) : 0 < z.a :=
  lt_of_le_of_ne ho.nonnegative (by
    intro h
    rw [(square_first hz).1,← h] at hp
    norm_num at hp)

theorem top_agree (hp : 0 < r 0) (hz : r = Q s z) (ho : oriented z)
    (hw : r = Q s w) (hw' : oriented w) :
    z.a = w.a ∧ z.c = w.c ∧ z.d = w.d := by
  obtain ⟨a,b,c⟩ := square_first hz
  obtain ⟨a',b',c'⟩ := square_first hw
  have ha := (sq_eq_sq₀ ho.nonnegative hw'.nonnegative).mp (a.symm.trans a')
  have hn : 2*w.a ≠ 0 := mul_ne_zero (by norm_num) (positive_a hp hw hw').ne'
  rw [ha] at b c
  exact ⟨ha,mul_left_cancel₀ hn (b.symm.trans b'),mul_left_cancel₀ hn (c.symm.trans c')⟩

theorem B_agree (h : s.2.2 ≠ 0) (hp : 0 < r 0)
    (hz : r = Q s z) (ho : oriented z) (hw : r = Q s w) (hw' : oriented w) :
    z.b^2 = w.b^2 := by
  obtain ⟨_,hc,hd⟩ := top_agree hp hz ho hw hw'
  have ht := (square_last hz).2.2
  rw [hc,hd] at ht
  exact mul_left_cancel₀ h (by linarith only [ht,(square_last hw).2.2])

theorem positive_sign (h : s.2.2 ≠ 0) (hp : 0 < r 0)
    (hz : r = Q s z) (ho : oriented z) (hw : r = Q s w) (hw' : oriented w)
    (hs : 0 ≤ z.b ↔ 0 ≤ w.b) : z = w := by
  obtain ⟨ha,hc,hd⟩ := top_agree hp hz ho hw hw'
  apply quad_equal ha _ hc hd
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (B_agree h hp hz ho hw hw') with e|e
  · exact e
  by_cases hb : 0 ≤ z.b
  · linarith only [hb, hs.mp hb,e]
  have hb' := mt hs.mpr hb
  linarith only [hb,hb',e]

def fourZero (s : Axes) (r : Six) :=
  r 1 = 0 ∧ r 2 = 0 ∧ left s r = 0 ∧ right s r = 0

theorem four_of_both (h : s.2.2 ≠ 0) (hz : r = Q s z) (ha : r 1 = 0) (hb : r 2 = 0) :
    fourZero s r := by
  refine ⟨ha,hb,?_⟩
  rw [hz,square_left h,square_right h,← hz,ha,hb,zero_mul]
  exact ⟨rfl,rfl⟩

theorem positive_double (h : s.2.2 ≠ 0) (hp : 0 < r 0)
    (hz : r = Q s z) (ho : oriented z) (hw : r = Q s w) (hw' : oriented w)
    (hne : z ≠ w) : fourZero s r := by
  obtain ⟨ha,hc,hd⟩ := top_agree hp hz ho hw hw'
  have hn : z.b ≠ w.b := fun e => hne (quad_equal ha e hc hd)
  have he := B_agree h hp hz ho hw hw'
  obtain ⟨u,v,_⟩ := square_last hz
  rw [hc,he] at u
  rw [hd,he] at v
  have hu : w.c = 0 := by
    by_contra hn'
    exact hn (mul_right_cancel₀ hn' (by linarith only [u,(square_last hw).1]))
  have hv : w.d = 0 := by
    by_contra hn'
    exact hn (mul_right_cancel₀ hn' (by linarith only [v,(square_last hw).2.1]))
  exact four_of_both h hw (by rw [(square_first hw).2.1,hu,mul_zero])
    (by rw [(square_first hw).2.2,hv,mul_zero])

end
end StructureCompetition.SevenMarks
