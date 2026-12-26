import SecondGradeDivision
import BRowSection

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 900000
variable {R:Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- The original three monic divisions preserve any four-color grade
closed under ring operations. This includes the valuation bounds. -/
theorem finite_high_graded_div (g:Grade R) {Y T:R[X]} (hy:Centered Y 32)
    (ht:Centered T 12) (hY:g.Good Y) (hT:g.Good T):
    g.Good (vOf Y T) ∧ g.Good (pOf Y T) ∧
      g.Good (wOf Y T) ∧ g.Good (lOf Y T):=by
  have h12:T.natDegree%4=0:=by rw [ht.degree]
  have hq:=g.good_div_mod Y T hY hT ht.monic h12
  have hp:=g.good_div_mod (Y/ₘT) T hq.1 hT ht.monic h12
  have hv:g.Good (vOf Y T):=hp.1
  have hV:=v_top hy ht
  have h8:(vOf Y T).natDegree%4=0:=by rw [hV.degree]
  have hw:=g.good_div_mod T (vOf Y T) hT hv hV.monic h8
  exact ⟨hv,hp.2,hw.1,hw.2⟩

theorem finite_high_fixL_good (g:Grade R) (rat0:∀ q:ℚ,g.pure 0 (algebraMap ℚ R q))
    {Y T:R[X]} (hy:Centered Y 32) (ht:Centered T 12)
    (hY:g.Good Y) (hT:g.Good T) (k:ℕ) (goal:R) (hg:g.pure k goal):
    g.Good (fixL Y T k goal):=by
  have h:=finite_high_graded_div g hy ht hY hT
  unfold fixL third
  exact g.good_add hT (g.mono (by
    simpa only [zero_add,sub_eq_add_neg] using g.mul (rat0 (1/3)) (g.add hg (g.neg (h.2.2.2 k)))))

theorem finite_high_fixP_good (g:Grade R) (rat0:∀ q:ℚ,g.pure 0 (algebraMap ℚ R q))
    {Y T:R[X]} (hy:Centered Y 32) (ht:Centered T 12)
    (hY:g.Good Y) (hT:g.Good T) (k:ℕ) (goal:R) (hg:g.pure k goal):
    g.Good (fixP Y T k goal):=by
  have h:=finite_high_graded_div g hy ht hY hT
  have hp:g.pure k ((pOf Y T).coeff (8+k)):=g.period (by omega) (h.2.1 (8+k))
  unfold fixP half
  exact g.good_add hT (g.mono (by
    simpa only [zero_add,sub_eq_add_neg] using g.mul (rat0 (1/2)) (g.add hp (g.neg hg))))

/-- The exact actual polynomial section T0–T6 at x=0 has the same
four-color valuation grade. In particular all high mixed coefficients
can be bounded before taking residues, without expanding the rows. -/
theorem finite_high_section_zero_good (g:Grade R)
    (rat0:∀ q:ℚ,g.pure 0 (algebraMap ℚ R q))
    {Y:R[X]} (hy:Centered Y 32) (hY:g.Good Y) (w:RowInput R)
    (ha:g.pure 10 w.a) (hb:g.pure 9 w.b) (hd:g.pure 8 w.d)
    (hf:g.pure 6 w.f) (hg:g.pure 5 w.g) (hx:w.x=0):
    g.Good (sectionT Y w):=by
  have hT0:g.Good (T0 w):=by
    unfold T0
    exact g.good_add (g.good_add (g.good_add (g.high (by decide)) (g.mono ha)) (g.mono hb)) (g.mono hd)
  have hT1:g.Good (T1 Y w):=
    finite_high_fixL_good g rat0 hy (T0_center w) hY hT0 7 0 (g.zero 7)
  have hT2:g.Good (T2 Y w):=
    finite_high_fixL_good g rat0 hy (T1_center Y w) hY hT1 6 w.f hf
  have hT3:g.Good (T3 Y w):=
    finite_high_fixL_good g rat0 hy (T2_center Y w) hY hT2 5 w.g hg
  have hT4:g.Good (T4 Y w):=by
    unfold T4
    rw [hx,zero_mul]
    exact finite_high_fixP_good g rat0 hy (T3_center Y w) hY hT3 3 0 (g.zero 3)
  have hT5:g.Good (T5 Y w):=
    finite_high_fixP_good g rat0 hy (T4_center Y w) hY hT4 2 0 (g.zero 2)
  unfold sectionT
  rw [hx,mul_zero,zero_mul]
  exact finite_high_fixP_good g rat0 hy (T5_center Y w) hY hT5 1 0 (g.zero 1)

/-- Actual h0 and h1 from the original high quadratic both belong to the
mixed grade. The coefficients are read from the actual monic divisions. -/
theorem finite_high_section_mixed (g:Grade R)
    (rat0:∀ q:ℚ,g.pure 0 (algebraMap ℚ R q))
    {Y:R[X]} (hy:Centered Y 32) (hY:g.Good Y) (w:RowInput R)
    (ha:g.pure 10 w.a) (hb:g.pure 9 w.b) (hd:g.pure 8 w.d)
    (hf:g.pure 6 w.f) (hg:g.pure 5 w.g) (hx:w.x=0):
    let T:=sectionT Y w
    let W:=wOf Y T
    g.pure 3 ((pOf Y T).coeff 7) ∧
      g.pure 3 ((lOf Y T).coeff 3-W.coeff 2*w.g-W.coeff 1*w.f):=by
  dsimp only
  have hT:=finite_high_section_zero_good g rat0 hy hY w ha hb hd hf hg hx
  have h:=finite_high_graded_div g hy (section_center Y w) hY hT
  have h0:g.pure 3 ((pOf Y (sectionT Y w)).coeff 7):=
    g.period (by decide) (h.2.1 7)
  have h2:g.pure 3 ((wOf Y (sectionT Y w)).coeff 2*w.g):=
    g.period (by decide) (g.mul (h.2.2.1 2) hg)
  have h1:g.pure 3 ((wOf Y (sectionT Y w)).coeff 1*w.f):=
    g.period (by decide) (g.mul (h.2.2.1 1) hf)
  refine ⟨h0,?_⟩
  simpa only [sub_eq_add_neg] using g.add (g.add (h.2.2.2 3) (g.neg h2)) (g.neg h1)

#print axioms finite_high_section_mixed
end
end MultiplicationBudget.BRowBridge
