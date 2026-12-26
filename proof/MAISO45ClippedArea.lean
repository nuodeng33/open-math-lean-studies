module

public import MAISO45Integrals
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
# O45: polynomial integration on clipped squares

Vertical slicing uses the intersections of the clipping lines and the
horizontal sides of the square. Between consecutive abscissae, one affine
bound supplies each end of the vertical slice. Polynomial integration
then evaluates the strip without any change of variables.
-/

open Filter MeasureTheory Set
open scoped Interval
open MAIS.O45Integrals (affine_guard_agrees_between_cuts)

namespace MAIS.O45ClippedArea

noncomputable section

/-- A polynomial in the second coordinate with polynomial coefficients in
the first coordinate. -/
abbrev PlanePolynomial := Polynomial (Polynomial ℝ)

def PlanePolynomial.value (p : PlanePolynomial) (x y : ℝ) : ℝ :=
  p.eval₂ (Polynomial.evalRingHom x) y

/-- The signed integral of an ordinary real polynomial on an interval. -/
def polynomialIntegral (p : Polynomial ℝ) (a b : ℝ) : ℝ :=
  p.sum fun n c => c * ((b^(n+1)-a^(n+1))/(n+1))

private theorem integral_eval₂ {R : Type*} [Semiring R] (e : R →+* ℝ)
    (p : Polynomial R) (a b : ℝ) :
    (∫ y in a..b, p.eval₂ e y) =
      p.sum fun n c => e c * ((b^(n+1)-a^(n+1))/(n+1)) := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n _
    rw [intervalIntegral.integral_const_mul, integral_pow]
  · intro n _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem integral_polynomial_eq (p : Polynomial ℝ) (a b : ℝ) :
    (∫ x in a..b, p.eval x) = polynomialIntegral p a b :=
  integral_eval₂ (RingHom.id ℝ) p a b

/-- The inner integral along affine bounds is itself a polynomial in the
outer coordinate. -/
def slicePolynomial (p : PlanePolynomial) (L U : Polynomial ℝ) : Polynomial ℝ :=
  p.sum fun n c => c * Polynomial.C ((n+1 : ℝ)⁻¹) * (U^(n+1)-L^(n+1))

theorem integral_polynomial_slice_eq (p : PlanePolynomial) (L U : Polynomial ℝ) (x : ℝ) :
    (∫ y in L.eval x..U.eval x, p.value x y) = (slicePolynomial p L U).eval x := by
  simp only [PlanePolynomial.value]
  rw [integral_eval₂]
  unfold slicePolynomial
  simp only [Polynomial.sum_def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow]
  apply Finset.sum_congr rfl
  intro n _
  rw [Polynomial.coe_evalRingHom, div_eq_mul_inv]
  ring

private theorem continuous_planePolynomial (p : PlanePolynomial) :
    Continuous (fun q : ℝ × ℝ => p.value q.1 q.2) := by
  simp only [PlanePolynomial.value, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact continuous_finsetSum _ fun _ _ =>
    ((Polynomial.continuous _).comp continuous_fst).mul (continuous_snd.pow _)

/-- One affine inequality in the square, with either open or closed
boundary. This includes vertical and constant guards. -/
structure Constraint where
  a : ℝ
  b : ℝ
  c : ℝ
  strict : Bool

def Constraint.accepts (g : Constraint) (t : ℝ) : Prop :=
  if g.strict then 0 < t else 0 ≤ t

def Constraint.holds (g : Constraint) (x y : ℝ) : Prop :=
  g.accepts (g.a*x+g.b*y+g.c)

def clipped (guards : Finset Constraint) (x y : ℝ) : Prop :=
  ∀ g ∈ guards, g.holds x y

private theorem measurableSet_holds (g : Constraint) :
    MeasurableSet {q : ℝ × ℝ | g.holds q.1 q.2} := by
  have h : Continuous (fun q : ℝ × ℝ => g.a*q.1+g.b*q.2+g.c) := by fun_prop
  unfold Constraint.holds Constraint.accepts
  split_ifs
  · exact measurableSet_lt measurable_const h.measurable
  · exact measurableSet_le measurable_const h.measurable

theorem measurableSet_clipped (guards : Finset Constraint) :
    MeasurableSet {q : ℝ × ℝ | clipped guards q.1 q.2} := by
  classical
  have h : {q : ℝ × ℝ | clipped guards q.1 q.2} =
      ⋂ g ∈ guards, {q : ℝ × ℝ | g.holds q.1 q.2} := by ext q; simp [clipped]
  rw [h]
  exact MeasurableSet.biInter guards.countable_toSet (fun g _ => measurableSet_holds g)

/-- The polynomial integrand restricted to all guards. -/
def clippedIntegrand (guards : Finset Constraint) (p : PlanePolynomial) (x y : ℝ) : ℝ :=
  {q : ℝ × ℝ | clipped guards q.1 q.2}.indicator (fun q => p.value q.1 q.2) (x,y)

private theorem integrable_slice (guards : Finset Constraint) (p : PlanePolynomial) (x : ℝ) :
    IntervalIntegrable (clippedIntegrand guards p x) volume 0 1 := by
  let s := {y : ℝ | clipped guards x y}
  have hs : MeasurableSet s :=
    (measurableSet_clipped guards).preimage (measurable_const.prodMk measurable_id)
  have hf : IntervalIntegrable (p.value x) volume 0 1 :=
    ((continuous_planePolynomial p).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  exact ⟨hf.1.indicator hs, hf.2.indicator hs⟩

private theorem integrable_slices (guards : Finset Constraint) (p : PlanePolynomial) :
    IntervalIntegrable (fun x => ∫ y in (0:ℝ)..1, clippedIntegrand guards p x y)
      volume 0 1 := by
  let I := Ioc (0 : ℝ) 1
  have h : IntegrableOn (fun q : ℝ × ℝ => p.value q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    (continuous_planePolynomial p).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hprod : Integrable (fun q : ℝ × ℝ => p.value q.1 q.2)
      ((volume.restrict I).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    exact h.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hi := hprod.indicator (measurableSet_clipped guards)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact hi.integral_prod_left

abbrev Line := ℝ × ℝ

def lineValue (L : Line) (x : ℝ) : ℝ := L.1*x+L.2

def linePolynomial (L : Line) : Polynomial ℝ :=
  Polynomial.C L.1 * Polynomial.X + Polynomial.C L.2

private theorem eval_linePolynomial (L : Line) (x : ℝ) :
    (linePolynomial L).eval x = lineValue L x := by simp [linePolynomial, lineValue]

def Constraint.bound (g : Constraint) : Line := (-g.a/g.b,-g.c/g.b)

private theorem Constraint.factor (g : Constraint) (hb : g.b ≠ 0) (x y : ℝ) :
    g.a*x+g.b*y+g.c = g.b*(y-lineValue g.bound x) := by
  unfold lineValue Constraint.bound
  dsimp
  field_simp
  ring

def lowerLines (guards : Finset Constraint) : Finset Line := by
  classical
  exact insert (0,0) ((guards.filter (fun g => 0 < g.b)).image Constraint.bound)

def upperLines (guards : Finset Constraint) : Finset Line := by
  classical
  exact insert (0,1) ((guards.filter (fun g => g.b < 0)).image Constraint.bound)

def allLines (guards : Finset Constraint) : Finset Line := by
  classical
  exact lowerLines guards ∪ upperLines guards

def lowerAt (guards : Finset Constraint) (m : ℝ) : Line :=
  (Finset.exists_max_image (lowerLines guards) (fun L => lineValue L m)
    (by unfold lowerLines; exact Finset.insert_nonempty _ _)).choose

def upperAt (guards : Finset Constraint) (m : ℝ) : Line :=
  (Finset.exists_min_image (upperLines guards) (fun L => lineValue L m)
    (by unfold upperLines; exact Finset.insert_nonempty _ _)).choose

private theorem lowerAt_spec (guards : Finset Constraint) (m : ℝ) :
    lowerAt guards m ∈ lowerLines guards ∧
       ∀ L ∈ lowerLines guards, lineValue L m ≤ lineValue (lowerAt guards m) m :=
  (Finset.exists_max_image (lowerLines guards) _ (by
    unfold lowerLines
    exact Finset.insert_nonempty _ _)).choose_spec

private theorem upperAt_spec (guards : Finset Constraint) (m : ℝ) :
    upperAt guards m ∈ upperLines guards ∧
       ∀ U ∈ upperLines guards, lineValue (upperAt guards m) m ≤ lineValue U m :=
  (Finset.exists_min_image (upperLines guards) _ (by
    unfold upperLines
    exact Finset.insert_nonempty _ _)).choose_spec

/-- Only two types of abscissae can change a slice: a zero of a vertical
guard, or an intersection of two distinct-slope boundary lines. -/
def criticalCuts (guards : Finset Constraint) : Finset ℝ := by
  classical
  let vertical := (guards.filter (fun g => g.b = 0 ∧ g.a ≠ 0)).image (fun g => -g.c/g.a)
  let pairs := (allLines guards ×ˢ allLines guards).filter (fun q => q.1.1 ≠ q.2.1)
  exact vertical ∪ pairs.image (fun q => -(q.2.2-q.1.2)/(q.2.1-q.1.1))

/-- Enumerate possible abscissae using just arithmetic. The list can
contain extra cuts, and includes zero from total division by zero. The
vertical-slice proof permits any interior refinement of the true cuts. -/
def candidateAbscissae {R : Type*} [Zero R] [One R] [Neg R] [Sub R] [Div R]
    (coefficients : List (R × R × R)) : List R :=
  let lines : List (R × R) := (0,0) :: (0,1) ::
    coefficients.map (fun g => (-g.1 / g.2.1, -g.2.2 / g.2.1))
  coefficients.map (fun g => -g.2.2 / g.1) ++
    lines.flatMap (fun F => lines.map (fun G => -(G.2 - F.2) / (G.1 - F.1)))

theorem criticalCuts_mem_candidateAbscissae (guards : Finset Constraint)
    (coefficients : List (ℝ × ℝ × ℝ))
    (hc : ∀ g ∈ guards, (g.a,g.b,g.c) ∈ coefficients) {t : ℝ}
    (ht : t ∈ criticalCuts guards) : t ∈ candidateAbscissae coefficients := by
  classical
  let lines : List Line := (0,0) :: (0,1) ::
    coefficients.map (fun g => (-g.1 / g.2.1, -g.2.2 / g.2.1))
  have hl (L : Line) (hL : L ∈ allLines guards) : L ∈ lines := by
    simp only [allLines, lowerLines, upperLines, Finset.mem_union, Finset.mem_insert,
      Finset.mem_image, Finset.mem_filter] at hL
    rcases hL with (rfl | ⟨g,hg,rfl⟩) | (rfl | ⟨g,hg,rfl⟩)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hc g hg.1, rfl⟩))
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hc g hg.1, rfl⟩))
  unfold criticalCuts at ht
  rcases Finset.mem_union.mp ht with h | h
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨_, hc g (Finset.mem_filter.mp hg).1, rfl⟩
  · obtain ⟨⟨F,G⟩, hg, rfl⟩ := Finset.mem_image.mp h
    have hh := Finset.mem_product.mp (Finset.mem_filter.mp hg).1
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨F, hl F hh.1, List.mem_map.mpr ⟨G, hl G hh.2, rfl⟩⟩

private theorem card_allLines_le (guards : Finset Constraint) :
    (allLines guards).card ≤ guards.card + 2 := by
  classical
  let candidates := insert ((0, 0) : Line) (insert (0, 1) (guards.image Constraint.bound))
  have hsub : allLines guards ⊆ candidates := by
    intro L hL
    simp only [allLines, lowerLines, upperLines, Finset.mem_union, Finset.mem_insert,
      Finset.mem_image, Finset.mem_filter] at hL
    rcases hL with (rfl | ⟨g, hg, rfl⟩) | (rfl | ⟨g, hg, rfl⟩)
    · simp [candidates]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hg.1))
    · simp [candidates]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hg.1))
  have hc : candidates.card ≤ (guards.image Constraint.bound).card + 2 := by
    unfold candidates
    calc
      _ ≤ (insert ((0, 1) : Line) (guards.image Constraint.bound)).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
  exact (Finset.card_le_card hsub).trans
    (hc.trans (Nat.add_le_add_right Finset.card_image_le 2))

/-- A finite upper bound on candidate abscissae before discarding exterior
points. There is at most one vertical cut per guard and at most one
intersection per ordered pair of boundary lines, including the two edges
of the unit square. -/
theorem card_criticalCuts_le (guards : Finset Constraint) :
    (criticalCuts guards).card ≤ guards.card + (guards.card + 2) ^ 2 := by
  classical
  unfold criticalCuts
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  · have hp := (Finset.card_filter_le (allLines guards ×ˢ allLines guards)
      (fun q : Line × Line => q.1.1 ≠ q.2.1))
    refine Finset.card_image_le.trans (hp.trans ?_)
    rw [Finset.card_product, pow_two]
    exact Nat.mul_le_mul (card_allLines_le guards) (card_allLines_le guards)

private theorem comparison_constant {guards : Finset Constraint} {l r x m : ℝ}
    (hx : x ∈ Ioo l r) (hm : m ∈ Ioo l r)
    (hcuts : ∀ t ∈ criticalCuts guards, t ∉ Ioo l r)
    {F G : Line} (hF : F ∈ allLines guards) (hG : G ∈ allLines guards) :
    (lineValue F x ≤ lineValue G x ↔ lineValue F m ≤ lineValue G m) := by
  classical
  have hc : G.1-F.1 ≠ 0 → -(G.2-F.2)/(G.1-F.1) ∉ Ioo l r := by
    intro h
    apply hcuts
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨(F,G), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hF,hG⟩,
      fun he => h (sub_eq_zero.mpr he.symm)⟩, rfl⟩
  have hh := (affine_guard_agrees_between_cuts (G.1-F.1) (G.2-F.2) hx hm hc).2
  have he (t) : (G.1-F.1)*t+(G.2-F.2) = lineValue G t-lineValue F t := by
    unfold lineValue
    ring
  rwa [he x, he m, sub_nonneg, sub_nonneg] at hh

def verticalOK (guards : Finset Constraint) (x : ℝ) : Prop :=
  ∀ g ∈ guards, g.b = 0 → g.accepts (g.a*x+g.c)

private theorem verticalOK_constant {guards : Finset Constraint} {l r x m : ℝ}
    (hx : x ∈ Ioo l r) (hm : m ∈ Ioo l r)
    (hcuts : ∀ t ∈ criticalCuts guards, t ∉ Ioo l r) :
    verticalOK guards x ↔ verticalOK guards m := by
  classical
  have hp (g) (hg : g ∈ guards) (hb : g.b = 0) :
      g.accepts (g.a*x+g.c) ↔ g.accepts (g.a*m+g.c) := by
    have hc : g.a ≠ 0 → -g.c/g.a ∉ Ioo l r := by
      intro ha
      apply hcuts
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨g, Finset.mem_filter.mpr ⟨hg,hb,ha⟩,rfl⟩)
    have h := affine_guard_agrees_between_cuts g.a g.c hx hm hc
    unfold Constraint.accepts
    split_ifs
    · simpa only [not_le] using h.1.not
    · exact h.2
  exact ⟨fun h g hg hb => (hp g hg hb).1 (h g hg hb),
    fun h g hg hb => (hp g hg hb).2 (h g hg hb)⟩

private theorem lowerAt_is_bound {guards : Finset Constraint} {l r x m : ℝ}
    (hx : x ∈ Ioo l r) (hm : m ∈ Ioo l r)
    (hcuts : ∀ t ∈ criticalCuts guards, t ∉ Ioo l r)
    {L : Line} (hL : L ∈ lowerLines guards) :
    lineValue L x ≤ lineValue (lowerAt guards m) x := by
  classical
  obtain ⟨ht, h⟩ := lowerAt_spec guards m
  exact (comparison_constant hx hm hcuts (Finset.mem_union_left _ hL)
    (Finset.mem_union_left _ ht)).2 (h L hL)

private theorem upperAt_is_bound {guards : Finset Constraint} {l r x m : ℝ}
    (hx : x ∈ Ioo l r) (hm : m ∈ Ioo l r)
    (hcuts : ∀ t ∈ criticalCuts guards, t ∉ Ioo l r)
    {U : Line} (hU : U ∈ upperLines guards) :
    lineValue (upperAt guards m) x ≤ lineValue U x := by
  classical
  obtain ⟨ht, h⟩ := upperAt_spec guards m
  exact (comparison_constant hx hm hcuts (Finset.mem_union_right _ ht)
    (Finset.mem_union_right _ hU)).2 (h U hU)

private theorem clipped_implies_vertical {guards : Finset Constraint} {x y : ℝ}
    (hp : clipped guards x y) : verticalOK guards x := by
  intro g hg hb
  simpa [Constraint.holds, hb] using hp g hg

private theorem Constraint.nonneg_of_accepts {g : Constraint} {t : ℝ} (h : g.accepts t) : 0 ≤ t := by
  unfold Constraint.accepts at h
  split_ifs at h
  · exact h.le
  · exact h

private theorem Constraint.accepts_of_pos (g : Constraint) {t : ℝ} (h : 0 < t) : g.accepts t := by
  unfold Constraint.accepts
  split_ifs
  · exact h
  · exact h.le

private theorem clipped_bounds {guards : Finset Constraint} {x y m : ℝ}
    (hy : y ∈ Icc (0:ℝ) 1) (hp : clipped guards x y) :
    lineValue (lowerAt guards m) x ≤ y ∧ y ≤ lineValue (upperAt guards m) x := by
  classical
  constructor
  · have hL := (lowerAt_spec guards m).1
    rw [lowerLines, Finset.mem_insert] at hL
    rcases hL with hzero | hL
    · simpa [hzero, lineValue] using hy.1
    · obtain ⟨g, hg, h⟩ := Finset.mem_image.mp hL
      obtain ⟨hg, hb⟩ := Finset.mem_filter.mp hg
      have hn := Constraint.nonneg_of_accepts (hp g hg)
      rw [g.factor hb.ne'] at hn
      rw [← h]
      by_contra! he
      exact (mul_neg_of_pos_of_neg hb (sub_neg.mpr he)).not_ge hn
  · have hU := (upperAt_spec guards m).1
    rw [upperLines, Finset.mem_insert] at hU
    rcases hU with hone | hU
    · simpa [hone, lineValue] using hy.2
    · obtain ⟨g, hg, h⟩ := Finset.mem_image.mp hU
      obtain ⟨hg, hb⟩ := Finset.mem_filter.mp hg
      have hn := Constraint.nonneg_of_accepts (hp g hg)
      rw [g.factor hb.ne] at hn
      rw [← h]
      by_contra! he
      exact (mul_neg_of_neg_of_pos hb (sub_pos.mpr he)).not_ge hn

private theorem clipped_of_inside {guards : Finset Constraint} {l r x m y : ℝ}
    (hx : x ∈ Ioo l r) (hm : m ∈ Ioo l r)
    (hcuts : ∀ t ∈ criticalCuts guards, t ∉ Ioo l r) (hv : verticalOK guards x)
    (hy : y ∈ Ioo (lineValue (lowerAt guards m) x) (lineValue (upperAt guards m) x)) :
    clipped guards x y := by
  classical
  intro g hg
  rcases lt_trichotomy g.b 0 with hb | hb | hb
  · have hmem : g.bound ∈ upperLines guards :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hg,hb⟩))
    have hf := upperAt_is_bound hx hm hcuts hmem
    apply g.accepts_of_pos
    rw [g.factor hb.ne]
    exact mul_pos_of_neg_of_neg hb (sub_neg.mpr (hy.2.trans_le hf))
  · simpa [Constraint.holds, hb] using hv g hg hb
  · have hmem : g.bound ∈ lowerLines guards :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hg,hb⟩))
    have hf := lowerAt_is_bound hx hm hcuts hmem
    apply g.accepts_of_pos
    rw [g.factor hb.ne']
    exact mul_pos hb (sub_pos.mpr (hf.trans_lt hy.1))

open Classical in
private theorem inner_eq_slice {guards : Finset Constraint} (p : PlanePolynomial)
    {l r x m : ℝ} (hx : x ∈ Ioo l r) (hm : m ∈ Ioo l r)
    (hcuts : ∀ t ∈ criticalCuts guards, t ∉ Ioo l r) :
    let L := lineValue (lowerAt guards m) x
    let U := lineValue (upperAt guards m) x
    (∫ y in (0:ℝ)..1, clippedIntegrand guards p x y) =
      if verticalOK guards x ∧ L ≤ U then (∫ y in L..U, p.value x y) else 0 := by
  classical
  let L := lineValue (lowerAt guards m) x
  let U := lineValue (upperAt guards m) x
  change (∫ y in (0:ℝ)..1, clippedIntegrand guards p x y) =
    if verticalOK guards x ∧ L ≤ U then (∫ y in L..U, p.value x y) else 0
  have hL : 0 ≤ L := by
    have hmem : (0,0) ∈ lowerLines guards := by unfold lowerLines; simp
    have h := lowerAt_is_bound hx hm hcuts hmem
    simpa [lineValue, L] using h
  have hU : U ≤ 1 := by
    have hmem : (0,1) ∈ upperLines guards := by unfold upperLines; simp
    have h := upperAt_is_bound hx hm hcuts hmem
    simpa [lineValue, U] using h
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  by_cases h : verticalOK guards x ∧ L ≤ U
  · rw [ite_eq_left h, intervalIntegral.integral_of_le h.2, integral_Ioc_eq_integral_Ioo]
    have hI : Ioo L U ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hL hU
    have hEq : (fun y => clippedIntegrand guards p x y) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
        (Ioo L U).indicator (p.value x) := by
      have hneL : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ L := by simp [ae_iff]
      have hneU : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ U := by simp [ae_iff]
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hneL,
        ae_restrict_of_ae hneU] with y hy hyL hyU
      have hiff : clipped guards x y ↔ y ∈ Ioo L U := by
        constructor
        · intro hg
          have hb := clipped_bounds (m := m) (Ioo_subset_Icc_self hy) hg
          exact ⟨lt_of_le_of_ne hb.1 hyL.symm, lt_of_le_of_ne hb.2 hyU⟩
        · exact clipped_of_inside hx hm hcuts h.1
      by_cases hg : clipped guards x y
      · simp [clippedIntegrand, hg, hiff.mp hg]
      · have hn : y ∉ Ioo L U := fun hy' => hg (hiff.mpr hy')
        simp [clippedIntegrand, hg, hn]
    rw [integral_congr_ae hEq, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr hI]
  · rw [ite_eq_right h]
    have hEq : (fun y => clippedIntegrand guards p x y) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hn : ¬clipped guards x y := by
        intro hp
        have hb := clipped_bounds (m := m) (Ioo_subset_Icc_self hy) hp
        exact h ⟨clipped_implies_vertical hp, hb.1.trans hb.2⟩
      simp [clippedIntegrand, hn]
    rw [integral_congr_ae hEq]
    simp

/-- Evaluate a strip with the supplied lower and upper lines. Validity is
tested at the midpoint, where the choices of line are made. -/
def stripFromExtrema (guards : Finset Constraint) (p : PlanePolynomial) (l r : ℝ) (L U : Line) : ℝ := by
  classical
  let m := (l+r)/2
  exact if verticalOK guards m ∧ lineValue L m ≤ lineValue U m then
    polynomialIntegral (slicePolynomial p (linePolynomial L) (linePolynomial U)) l r else 0

/-- One strip of the clipping calculation. The midpoint fixes the active
lower and upper lines and the vertical guards throughout the open strip. -/
def stripIntegral (guards : Finset Constraint) (p : PlanePolynomial) (l r : ℝ) : ℝ :=
  let m := (l+r)/2
  stripFromExtrema guards p l r (lowerAt guards m) (upperAt guards m)

private theorem lines_eq_of_midpoint_agreement {guards : Finset Constraint} {l r m : ℝ}
    (hm : m ∈ Ioo l r) (hcuts : ∀ t ∈ criticalCuts guards, t ∉ Ioo l r)
    {F G : Line} (hF : F ∈ allLines guards) (hG : G ∈ allLines guards)
    (he : lineValue F m = lineValue G m) : F = G := by
  let x := (l+m)/2
  have hx : x ∈ Ioo l r := ⟨by dsimp [x]; linarith [hm.1], by dsimp [x]; linarith [hm.1, hm.2]⟩
  have hxm : x < m := by dsimp [x]; linarith [hm.1]
  have hex := le_antisymm ((comparison_constant hx hm hcuts hF hG).mpr he.le)
    ((comparison_constant hx hm hcuts hG hF).mpr he.ge)
  have hmul : (F.1-G.1)*(m-x) = 0 := by
    dsimp only [lineValue] at he hex
    linear_combination he - hex
  have hfirst : F.1 = G.1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hxm.ne'))
  apply Prod.ext hfirst
  dsimp only [lineValue] at he
  rw [hfirst] at he
  exact add_left_cancel he

/-- A strip can be evaluated using any active lower and upper line at
the midpoint. Ties there give the same affine line throughout the strip. -/
theorem stripIntegral_eq_of_extrema (guards : Finset Constraint) (p : PlanePolynomial)
    {l r : ℝ} (hlr : l < r) (hcuts : ∀ t ∈ criticalCuts guards, t ∉ Ioo l r)
    {L U : Line} (hL : L ∈ lowerLines guards) (hU : U ∈ upperLines guards)
    (hmax : ∀ F ∈ lowerLines guards, lineValue F ((l+r)/2) ≤ lineValue L ((l+r)/2))
    (hmin : ∀ F ∈ upperLines guards, lineValue U ((l+r)/2) ≤ lineValue F ((l+r)/2)) :
    stripIntegral guards p l r = stripFromExtrema guards p l r L U := by
  classical
  let m := (l+r)/2
  have hm : m ∈ Ioo l r := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  obtain ⟨hlo, hlo'⟩ := lowerAt_spec guards m
  obtain ⟨hup, hup'⟩ := upperAt_spec guards m
  have hl : lowerAt guards m = L :=
    lines_eq_of_midpoint_agreement hm hcuts (Finset.mem_union_left _ hlo)
      (Finset.mem_union_left _ hL) (le_antisymm (hmax _ hlo) (hlo' _ hL))
  have hu : upperAt guards m = U :=
    lines_eq_of_midpoint_agreement hm hcuts (Finset.mem_union_right _ hup)
      (Finset.mem_union_right _ hU) (le_antisymm (hup' _ hU) (hmin _ hup))
  change stripFromExtrema guards p l r (lowerAt guards m) (upperAt guards m) = _
  rw [hl, hu]

/-- No x-cut lies in the open strip. Its clipped integral is computed by
two successive polynomial antiderivatives, with no continuity assumption
on the restricted integrand at strip endpoints. -/
theorem stripIntegral_eq (guards : Finset Constraint) (p : PlanePolynomial)
    {l r : ℝ} (hlr : l < r) (hcuts : ∀ t ∈ criticalCuts guards, t ∉ Ioo l r) :
    (∫ x in l..r, ∫ y in (0:ℝ)..1, clippedIntegrand guards p x y) =
      stripIntegral guards p l r := by
  classical
  let m := (l+r)/2
  let L := lowerAt guards m
  let U := upperAt guards m
  let ok := verticalOK guards m ∧ lineValue L m ≤ lineValue U m
  have hm : m ∈ Ioo l r := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hPL : L ∈ allLines guards := Finset.mem_union_left _ (lowerAt_spec guards m).1
  have hPU : U ∈ allLines guards := Finset.mem_union_right _ (upperAt_spec guards m).1
  let f := fun x : ℝ => if ok then (slicePolynomial p (linePolynomial L) (linePolynomial U)).eval x else 0
  have heq (x : ℝ) (hx : x ∈ Ioo l r) :
      (∫ y in (0:ℝ)..1, clippedIntegrand guards p x y) = f x := by
    have hc : verticalOK guards x ∧ lineValue L x ≤ lineValue U x ↔ ok :=
      and_congr (verticalOK_constant hx hm hcuts) (comparison_constant hx hm hcuts hPL hPU)
    have hi := inner_eq_slice p hx hm hcuts
    rw [hi]
    change (if verticalOK guards x ∧ lineValue L x ≤ lineValue U x then _ else 0) = f x
    unfold f
    simp_rw [hc, ← eval_linePolynomial, integral_polynomial_slice_eq]
    rfl
  have hin : (∫ x in l..r, ∫ y in (0:ℝ)..1, clippedIntegrand guards p x y) =
      ∫ x in l..r, f x := by
    simp only [intervalIntegral.integral_of_le hlr.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo heq
  rw [hin]
  change (∫ x in l..r, f x) =
    if ok then polynomialIntegral (slicePolynomial p (linePolynomial L) (linePolynomial U)) l r else 0
  by_cases h : ok <;> simp [f, h, integral_polynomial_eq]

def sumStrips (guards : Finset Constraint) (p : PlanePolynomial) (l r : ℝ) :
    List ℝ → ℝ
  | [] => stripIntegral guards p l r
  | a :: more => stripIntegral guards p l a + sumStrips guards p a r more

private theorem integrable_slices_subinterval (guards : Finset Constraint) (p : PlanePolynomial)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable (fun x => ∫ y in (0:ℝ)..1, clippedIntegrand guards p x y)
      volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (integrable_slices guards p)
  exact h.mono_set (Ioc_subset_Ioc ha hb)

theorem sumStrips_eq (guards : Finset Constraint) (p : PlanePolynomial) {l r : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) (xs : List ℝ)
    (hs : xs.Pairwise (· < ·))
    (hin : ∀ x ∈ xs, x ∈ Ioo l r)
    (hcover : ∀ x ∈ criticalCuts guards, x ∈ Ioo l r → x ∈ xs) :
    (∫ x in l..r, ∫ y in (0:ℝ)..1, clippedIntegrand guards p x y) =
      sumStrips guards p l r xs := by
  induction xs generalizing l with
  | nil =>
    apply stripIntegral_eq guards p hlr
    intro x hx hx'
    exact List.not_mem_nil (hcover x hx hx')
  | cons a xs ih =>
    have ha := hin a (by simp)
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hs
    have hleft : ∀ x ∈ criticalCuts guards, x ∉ Ioo l a := by
      intro x hx h
      have hh := hcover x hx ⟨h.1, h.2.trans ha.2⟩
      rcases List.mem_cons.mp hh with he | he
      · exact h.2.ne he
      · exact h.2.not_gt (hfirst x he)
    have hin' (x) (hx : x ∈ xs) : x ∈ Ioo a r :=
      ⟨hfirst x hx, (hin x (List.mem_cons_of_mem _ hx)).2⟩
    have hc' (x) (hx : x ∈ criticalCuts guards) (h : x ∈ Ioo a r) : x ∈ xs := by
      have hm := hcover x hx ⟨ha.1.trans h.1, h.2⟩
      exact (List.mem_cons.mp hm).resolve_left h.1.ne'
    rw [sumStrips, ← stripIntegral_eq guards p ha.1 hleft,
      ← ih (hl.trans ha.1.le) ha.2 htail hin' hc',
      intervalIntegral.integral_add_adjacent_intervals
        (integrable_slices_subinterval guards p hl (ha.2.le.trans hr) ha.1.le)
        (integrable_slices_subinterval guards p (hl.trans ha.1.le) hr ha.2.le)]

/-- The full clipped area is given by a finite sign and polynomial
calculation on the square. Only interior abscissae are kept, so coincident
cuts, degenerate strips, and cuts on the edge need no special case. -/
def squareIntegral (guards : Finset Constraint) (p : PlanePolynomial) : ℝ := by
  classical
  let xs := (criticalCuts guards).filter (fun x => x ∈ Ioo (0:ℝ) 1)
  exact sumStrips guards p 0 1 (xs.sort (· ≤ ·))

theorem squareIntegral_eq (guards : Finset Constraint) (p : PlanePolynomial) :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, clippedIntegrand guards p x y) =
      squareIntegral guards p := by
  classical
  unfold squareIntegral
  apply sumStrips_eq guards p le_rfl le_rfl zero_lt_one _ (Finset.sortedLT_sort _).pairwise
  · intro x hx
    exact (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)).2
  · intro x hx hi
    exact (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hx,hi⟩)

/-- Complementing a guard reverses its affine form and exchanges open and
closed boundaries. Equality therefore belongs to exactly one sign cell. -/
def Constraint.complement (g : Constraint) : Constraint :=
  ⟨-g.a,-g.b,-g.c,!g.strict⟩

theorem Constraint.complement_holds (g : Constraint) (x y : ℝ) :
    g.complement.holds x y ↔ ¬g.holds x y := by
  have h : -g.a*x + -g.b*y + -g.c = -(g.a*x+g.b*y+g.c) := by ring
  unfold Constraint.holds Constraint.accepts Constraint.complement
  dsimp
  rw [h]
  cases g.strict <;> simp <;> constructor <;> intro h' <;> linarith only [h']

def guardMask {ι : Type*} (guards : ι → Constraint) (x y : ℝ) : ι → Bool := by
  classical
  exact fun i => decide ((guards i).holds x y)

def orientedGuards {ι : Type*} [Fintype ι] (guards : ι → Constraint)
    (mask : ι → Bool) : Finset Constraint := by
  classical
  exact Finset.univ.image (fun i => if mask i then guards i else (guards i).complement)

private theorem clipped_orientedGuards {ι : Type*} [Fintype ι] (guards : ι → Constraint)
    (mask : ι → Bool) (x y : ℝ) :
    clipped (orientedGuards guards mask) x y ↔ guardMask guards x y = mask := by
  classical
  unfold clipped orientedGuards
  simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies]
  constructor
  · intro h
    funext i
    have hi' := @h i
    cases hi : mask i <;> simpa [guardMask, hi, Constraint.complement_holds] using hi'
  · intro h i
    have he := congrFun h i
    cases hi : mask i <;> simpa [guardMask, hi, Constraint.complement_holds] using he

/-- The sum of exact clipped integrals over a complete case distinction on
the affine guards. Zero polynomials can omit unwanted masks. -/
def maskedSquareIntegral {ι : Type*} [Fintype ι] [DecidableEq ι] (guards : ι → Constraint)
    (polynomials : (ι → Bool) → PlanePolynomial) : ℝ :=
  ∑ mask, squareIntegral (orientedGuards guards mask) (polynomials mask)

private theorem masked_integrand_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (guards : ι → Constraint)
    (polynomials : (ι → Bool) → PlanePolynomial) (x y : ℝ) :
    (polynomials (guardMask guards x y)).value x y =
      ∑ mask, clippedIntegrand (orientedGuards guards mask) (polynomials mask) x y := by
  classical
  rw [Finset.sum_eq_single (guardMask guards x y)]
  · simp [clippedIntegrand, clipped_orientedGuards]
  · intro mask _ hne
    have hn : ¬clipped (orientedGuards guards mask) x y := by
      simpa [clipped_orientedGuards] using hne.symm
    simp [clippedIntegrand, hn]
  · simp

private theorem masked_inner_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (guards : ι → Constraint)
    (polynomials : (ι → Bool) → PlanePolynomial) (x : ℝ) :
    (∫ y in (0:ℝ)..1, (polynomials (guardMask guards x y)).value x y) =
      ∑ mask, ∫ y in (0:ℝ)..1, clippedIntegrand (orientedGuards guards mask)
        (polynomials mask) x y := by
  simp_rw [masked_integrand_sum guards polynomials x]
  exact intervalIntegral.integral_finsetSum (fun mask _ => integrable_slice _ _ _)

theorem integrable_masked_slices {ι : Type*} [Fintype ι] [DecidableEq ι] (guards : ι → Constraint)
    (polynomials : (ι → Bool) → PlanePolynomial) :
    IntervalIntegrable (fun x => ∫ y in (0:ℝ)..1,
      (polynomials (guardMask guards x y)).value x y) volume 0 1 := by
  simp_rw [masked_inner_sum guards polynomials]
  let f := fun mask x => ∫ y in (0:ℝ)..1, clippedIntegrand
    (orientedGuards guards mask) (polynomials mask) x y
  have hf (mask : ι → Bool) : IntervalIntegrable (f mask) volume 0 1 :=
    integrable_slices (orientedGuards guards mask) (polynomials mask)
  have hsum := IntervalIntegrable.sum (f := f) Finset.univ (fun mask _ => hf mask)
  convert hsum using 1
  funext x
  rw [Finset.sum_apply]

/-- Finite Boolean combinations of affine guards with polynomial values
are integrated by the same clipping calculation. -/
theorem maskedSquareIntegral_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (guards : ι → Constraint)
    (polynomials : (ι → Bool) → PlanePolynomial) :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1,
      (polynomials (guardMask guards x y)).value x y) = maskedSquareIntegral guards polynomials := by
  simp_rw [masked_inner_sum guards polynomials]
  rw [intervalIntegral.integral_finsetSum (fun mask _ => integrable_slices _ _)]
  unfold maskedSquareIntegral
  simp_rw [squareIntegral_eq]

end

#print axioms MAIS.O45ClippedArea.integral_polynomial_slice_eq
#print axioms MAIS.O45ClippedArea.card_criticalCuts_le
#print axioms MAIS.O45ClippedArea.criticalCuts_mem_candidateAbscissae
#print axioms MAIS.O45ClippedArea.stripIntegral_eq_of_extrema
#print axioms MAIS.O45ClippedArea.squareIntegral_eq
#print axioms MAIS.O45ClippedArea.maskedSquareIntegral_eq

end MAIS.O45ClippedArea
