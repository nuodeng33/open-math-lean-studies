import FirstPeakModel
import FirstPoleHigher

/-! Recover boundedness of the scaled section without assuming that
the scaled quartic, the quotient constant or either displacement is
bounded. The seventh equation gives the monic quadratic for P₁₁. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Model
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare Tail Cubic
open MF25.ReflectionSixthPacket
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 27000

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Y : K[X]} {w : RowInput K} (h : Model v Y w)

include h

theorem gradeY : (parityGrade v 1).Good Y := by
  intro i
  suffices e : v (Y.coeff i)≤1 from ⟨e,fun _ => e⟩
  by_cases hi : i<31
  · exact (h.small ⟨i,hi⟩).le
  by_cases he : i=32
  · rw [he,h.center.top,map_one]
  by_cases hp : i=31
  · subst i
    rw [h.center.prev (by decide),map_zero]
    exact zero_le
  rw [coeff_eq_zero_above h.center.degree.le (by omega),map_zero]
  exact zero_le

theorem change_eq :
    (pOf Y (sectionT Y w)).coeff 11=changeTerm Y w := by
  rw [(sectionT_ok h.center w).P11,changeTerm,baseSection,Source.section_h h.center,
    Source.section_h h.center]
  rfl

variable [Algebra PencilField K] (hc : CenteredAtZero v)
include hc

omit h in
theorem rat_grade {u : Γ} (q : ℚ) : (parityGrade v u).pure 0 (algebraMap ℚ K q) := by
  have ht := hc.bound (C (algebraMap ℚ (L 31) q))
  have e : baseMap K (C (algebraMap ℚ (L 31) q))=algebraMap ℚ K q :=
    DFunLike.congr_fun (Subsingleton.elim ((baseMap K).comp (C.comp (algebraMap ℚ (L 31))))
      (algebraMap ℚ K)) q
  rw [e] at ht
  exact ⟨ht,fun he => False.elim (by omega)⟩

theorem neutral : (parityGrade v 1).Good (baseSection Y w) := by
  unfold baseSection
  let g := parityGrade v 1
  have t (j : ℕ) (x : K) (hx : v x≤1) : g.pure j x := ⟨hx,fun _=>hx⟩
  refine from_p11 g (rat_grade hc) h.center h.gradeY _ (t _ _ h.a) (t _ _ h.b)
    (t _ _ h.d) (t _ _ h.f) (t _ _ h.g) ?_
  rw [(sectionT_ok h.center _).P11]
  change g.pure _ (0*_)
  rw [zero_mul]
  exact g.zero _

theorem p11 : v ((pOf Y (sectionT Y w)).coeff 11)≤1 := by
  let T := baseSection Y w
  let g := parityGrade v 1
  have ht : Centered T 12 := section_center _ _
  obtain ⟨hv,hp,hw,hl⟩ := finite_high_graded_div g h.center ht h.gradeY (h.neutral hc)
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have ho : v (hOf Y T)≤1 := by
    unfold hOf
    exact v.map_add_le (v.map_sub_le (v.map_sub_le (hv 3).1
      (Six.times_bounded _ (hv 6).1 (hw 1).1))
      (Six.times_bounded _ (hv 5).1 (hw 2).1))
      (Six.times_bounded _ (Six.times_bounded _ two.le (hw 2).1) (hw 1).1)
  have hs : v (slope Y w)≤1 := v.map_sub_le (v.map_sub_le (hl 3).1
    (Six.times_bounded _ (hw 2).1 h.g)) (Six.times_bounded _ (hw 1).1 h.f)
  rw [h.change_eq]
  exact monic_bound v (monic h.center w (congrFun h.solve 0)) two.le ho (hp 7).1 hs

theorem all_integral :
    let T := sectionT Y w
    (∀ j, v (T.coeff j)≤1) ∧
    (∀ j, v ((vOf Y T).coeff j)≤1) ∧ (∀ j, v ((wOf Y T).coeff j)≤1) ∧
    (∀ j, v ((lOf Y T).coeff j)≤1) ∧ (∀ j, v ((pOf Y T).coeff j)≤1) ∧
    (∀ j, v ((Y%ₘT).coeff j)≤1) := by
  let g := parityGrade v 1
  have t (j : ℕ) (x : K) (hx : v x≤1) : g.pure j x := ⟨hx,fun _=>hx⟩
  have s := from_p11 g (rat_grade hc) h.center h.gradeY w (t _ _ h.a) (t _ _ h.b)
    (t _ _ h.d) (t _ _ h.f) (t _ _ h.g) (t _ _ (h.p11 hc))
  have ht := section_center Y w
  obtain ⟨hv,hp,hw,hl⟩ := finite_high_graded_div g h.center ht h.gradeY s
  have m := (g.good_div_mod _ _ h.gradeY s ht.monic (by rw [ht.degree])).2
  exact ⟨fun j => (s j).1,fun j => (hv j).1,fun j => (hw j).1,fun j => (hl j).1,
    fun j => (hp j).1,fun j => (m j).1⟩

#print axioms gradeY
#print axioms change_eq
#print axioms neutral
#print axioms p11
#print axioms all_integral
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Model
