import OriginalSeedFrame

/-! The original radius 2^(-100) is kept for every coordinate of the input.
Both endpoint and root enclosures also keep the original root windows. -/
namespace Ch10Closure.OriginalPencil
open Ch10Closure.OneDirection StructureCompetition.PencilSelection
noncomputable section

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def brackets (D : CheckedChart) :=
  (D.p (exactDyad (lowerProposal-rootMargin))).positive &&
  (D.p (exactDyad (lowerProposal+rootMargin))).negative &&
  (D.p (exactDyad (upperProposal-rootMargin))).negative &&
  (D.p (exactDyad (upperProposal+rootMargin))).positive

theorem printed_brackets (z : Printed) :
    ∃ a : rootWindow lowerProposal, ∃ b : rootWindow upperProposal,
      ((seedChart z.val).fiber (seedPrefix z.val) a.val).p = 0 ∧
      ((seedChart z.val).fiber (seedPrefix z.val) b.val).p = 0 := by
  have h : brackets (chart z) = true := by
    change brackets (chart reference) = true
    decide +kernel
  let f := fun t => ((seedChart z.val).fiber (seedPrefix z.val) t).p
  have hc : Continuous f := by unfold f Chart.fiber combineRows; fun_prop
  simp only [brackets,Bool.and_eq_true] at h
  have hl : f (jetScalar (lowerProposal+rootMargin)) < 0 := CheckedScalar.neg h.1.1.2
  have hu : 0 < f (jetScalar (lowerProposal-rootMargin)) := CheckedScalar.pos h.1.1.1
  have hl' : f (jetScalar (upperProposal-rootMargin)) < 0 := CheckedScalar.neg h.1.2
  have hu' : 0 < f (jetScalar (upperProposal+rootMargin)) := CheckedScalar.pos h.2
  have he (m) : jetScalar (m-rootMargin) ≤ jetScalar (m+rootMargin) :=
    (rootMid m).property.1.trans (rootMid m).property.2
  obtain ⟨a,ha,h₁⟩ := intermediate_value_Icc' (he lowerProposal) hc.continuousOn ⟨hl.le,hu.le⟩
  obtain ⟨b,hb,h₂⟩ := intermediate_value_Icc (he upperProposal) hc.continuousOn ⟨hl'.le,hu'.le⟩
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,h₁,h₂⟩

def rootTests (z : Printed) (a : rootWindow lowerProposal) (b : rootWindow upperProposal) :=
  let D := chart z
  let P := frame z
  let x := rootScalar a
  let y := rootScalar b
  endTests D P x && endTests D P y &&
    (x*100-23).positive && (25-x*100).positive &&
    (y*100-36).positive && (38-y*100).positive &&
    (D.alpha P x).negative && (D.alpha P y).positive &&
    (D.last P x).positive && (D.last P y).negative &&
    ((D.rho P x-D.rho P y)*1000-13).positive

/- The Boolean acceptance tests read only the integer enclosures. Split
the closed computation from the equality of the interval inputs so that
the real coordinates never have to be unfolded during the decision. -/
private theorem closed_check : rootTests reference (rootMid lowerProposal) (rootMid upperProposal) = true := by
  decide +kernel

private lemma plus_box (a b : CheckedScalar) : (a+b).box = a.box.plus b.box := rfl
private lemma times_box (a b : CheckedScalar) : (a*b).box = a.box.times b.box := rfl
private lemma minus_box (a b : CheckedScalar) : (a-b).box = a.box.plus b.box.negate := rfl
private lemma div_box (a b : CheckedScalar) : (a/b).box = a.box.times b.box.reciprocal := rfl
private lemma neg_box (a : CheckedScalar) : (-a).box = a.box.negate := rfl
private lemma sq_box (a : CheckedScalar) : a.sq.box = a.box.times a.box := rfl

theorem all_tests (z : Printed) (a : rootWindow lowerProposal) (b : rootWindow upperProposal) :
    rootTests z a b = true := by
  refine Eq.trans ?_ closed_check
  have hx : (rootScalar a).box = (rootScalar (rootMid lowerProposal)).box := rfl
  have hy : (rootScalar b).box = (rootScalar (rootMid upperProposal)).box := rfl
  have d0 : (chart z).i.box = (chart reference).i.box := rfl
  have d1 : (chart z).j.box = (chart reference).j.box := rfl
  have d2 : (chart z).r.box = (chart reference).r.box := rfl
  have d3 : (chart z).linear.p.box = (chart reference).linear.p.box := rfl
  have d4 : (chart z).linear.i.box = (chart reference).linear.i.box := rfl
  have d5 : (chart z).linear.j.box = (chart reference).linear.j.box := rfl
  have d6 : (chart z).base.i.box = (chart reference).base.i.box := rfl
  have d7 : (chart z).base.j.box = (chart reference).base.j.box := rfl
  have p0 : (frame z).h.box = (frame reference).h.box := rfl
  have p1 : (frame z).u.box = (frame reference).u.box := rfl
  have p2 : (frame z).v.box = (frame reference).v.box := rfl
  simp only [rootTests,endTests,CheckedChart.rho,CheckedChart.last,CheckedChart.alpha,
    CheckedChart.nu,CheckedChart.mass,CheckedChart.det,CheckedChart.bx,CheckedChart.byCoord,
    CheckedScalar.nonzero,CheckedScalar.negative,CheckedScalar.positive,plus_box,times_box,
    minus_box,div_box,neg_box,sq_box,hx,hy,d0,d1,d2,d3,d4,d5,d6,d7,p0,p1,p2]

theorem printed_roots (z : Printed) :
    ∃ x y, RootPair (seedChart z.val) (seedPrefix z.val) x y := by
  obtain ⟨a,b,ha,hb⟩ := printed_brackets z
  have h := all_tests z a b
  simp only [rootTests,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,hl⟩,hu⟩,hl'⟩,hu'⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := h
  have he : 0 < a.val*100-23 := CheckedScalar.pos hl
  have hf : 0 < 25-a.val*100 := CheckedScalar.pos hu
  have hg : 0 < b.val*100-36 := CheckedScalar.pos hl'
  have hh : 0 < 38-b.val*100 := CheckedScalar.pos hu'
  refine ⟨a.val,b.val,regularEnd_of_tests h₁ ha,regularEnd_of_tests h₂ hb,
    ⟨by linarith only [he],by linarith only [hf]⟩,
    ⟨by linarith only [hg],by linarith only [hh]⟩,
    ⟨CheckedScalar.neg h₃,CheckedScalar.pos h₄,CheckedScalar.pos h₅,CheckedScalar.neg h₆⟩,?_⟩
  let D := chart z
  let P := frame z
  let q := (D.rho P (rootScalar a)).val-(D.rho P (rootScalar b)).val
  have hk : 0 < q*1000-13 := CheckedScalar.pos h₇
  change 13/1000 < q
  linarith only [hk]

theorem ratio_unequal {D : Chart} {P : Prefix} {x y : ℝ} (h : RootPair D P x y) :
    D.j P x / D.alpha P x ≠ D.j P y / D.alpha P y := by
  intro he
  have hr := h.ratio
  unfold separatedRatio at hr
  rw [mul_comm P.h (D.alpha P x),mul_comm P.h (D.alpha P y),
    ← div_div,← div_div,he,sub_self] at hr
  norm_num at hr

def Guards (z : SeedVector) : Prop :=
  let P := seedPrefix z
  let D := seedChart z
  P.h < 0 ∧ GoodInfinity D P ∧
    ∃ a b, RootPair D P a b ∧ D.j P a / D.alpha P a ≠ D.j P b / D.alpha P b

theorem original_seed_guards {z : SeedVector} (h : OriginalBox (listSeed z)) : Guards z := by
  let w : Printed := ⟨z,h⟩
  obtain ⟨a,b,hab⟩ := printed_roots w
  exact ⟨printed_residue w,printed_parallel w,a,b,hab,ratio_unequal hab⟩

def readSeed (x : List ℝ) : SeedVector := fun j => x.getD j.val 0

theorem original_box_guards (x : List ℝ) (hx : OriginalBox x) : Guards (readSeed x) := by
  apply original_seed_guards
  refine ⟨by simp [listSeed],?_⟩
  intro i hi
  rw [listSeed_get _ _ hi]
  exact hx.2 i hi

#print axioms original_seed_guards
#print axioms original_box_guards
end
end Ch10Closure.OriginalPencil
