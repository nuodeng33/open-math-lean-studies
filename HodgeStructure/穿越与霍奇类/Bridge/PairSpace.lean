import StructureCompetition.StableCore.CoreEquivalence
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Ring.Units

open StructureCompetition Set Filter Topology Module
open scoped InnerProductSpace
noncomputable section
namespace PairExtension

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

abbrev Op (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H
abbrev Pair (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] := Op H × Op H

/-- Legal matrix pairs with an orthogonal projection recording the maximal
    rectangle of independently interchangeable inputs. -/
def Data (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  {z : Pair H × Op H // z.1.1 * z.2 = 0 ∧ z.2 * z.1.2 = z.1.2 ∧
      z.2 * z.2 = z.2 ∧ star z.2 = z.2}

instance : TopologicalSpace (Data H) := by unfold Data; infer_instance

def output (x : Data H) : Pair H := x.val.1
def mark (x : Data H) : Op H := x.val.2

omit [FiniteDimensional ℂ H] in
theorem output_cont : Continuous (output (H := H)) := by
  unfold output
  exact continuous_subtypeVal.fst

omit [FiniteDimensional ℂ H] in
theorem mark_cont : Continuous (mark (H := H)) := by
  unfold mark
  exact continuous_subtypeVal.snd

omit [FiniteDimensional ℂ H] in
theorem legal (x : Data H) : (output x).1 * (output x).2 = 0 := by
  have a : (output x).1 * mark x = 0 := x.property.1
  have b : mark x * (output x).2 = (output x).2 := x.property.2.1
  rw [← b, ← mul_assoc, a, zero_mul]

def dimR (P : Op H) := finrank ℂ (LinearMap.range P.toLinearMap)
def level (x : Data H) := dimR (mark x)

omit [CompleteSpace H] in
theorem nearby {P Q : Op H} (hp : P * P = P) (hd : dist P Q < 1) :
    dimR P ≤ dimR Q := by
  let e := Q.toLinearMap.rangeRestrict.comp (LinearMap.range P.toLinearMap).subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := e)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have qx : Q x = 0 := congrArg Subtype.val hx
  have px : P x = x := by
    obtain ⟨y, hy⟩ := x.property
    have h : P y = (x : H) := hy
    rw [← h]
    exact DFunLike.congr_fun hp y
  apply Subtype.ext
  change (x : H) = 0
  by_contra h
  have t := (P - Q).le_opNorm x
  change ‖P x - Q x‖ ≤ ‖P-Q‖ * ‖(x : H)‖ at t
  rw [px, qx, sub_zero] at t
  rw [dist_eq_norm] at hd
  exact (not_lt.mpr t) (by simpa using mul_lt_mul_of_pos_right hd (norm_pos_iff.mpr h))

theorem level_cont : Continuous (level (H := H)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : ∀ᶠ y in 𝓝 x, dist (mark y) (mark x) < 1 :=
    (mark_cont.continuousAt (x := x)).eventually (Metric.ball_mem_nhds _ one_pos)
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with y hy
  exact le_antisymm (nearby x.property.2.2.1 (by rwa [dist_comm]))
    (nearby y.property.2.2.1 hy)

omit [CompleteSpace H] in
theorem rank_pair {P Q : Op H} (h : P * Q = 0) :
    dimR P + dimR Q ≤ finrank ℂ H := by
  have t : LinearMap.range Q.toLinearMap ≤ LinearMap.ker P.toLinearMap :=
    LinearMap.range_le_ker_iff.mpr (congrArg ContinuousLinearMap.toLinearMap h)
  exact (Nat.add_le_add_left (Submodule.finrank_mono t) _).trans
    (LinearMap.finrank_range_add_finrank_ker P.toLinearMap).le

omit [CompleteSpace H] in
theorem range_retraction {P Q : Op H} (h : P * Q = Q) : dimR Q ≤ dimR P := by
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  exact ⟨Q x, DFunLike.congr_fun h x⟩

def sample (V : Submodule ℂ H) : Pair H := (1 - V.starProjection, V.starProjection)

omit [CompleteSpace H] in
theorem sq_proj (V : Submodule ℂ H) :
    V.starProjection * V.starProjection = V.starProjection := by
  ext x
  change V.starProjection (V.starProjection x) = V.starProjection x
  exact Submodule.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x)

omit [CompleteSpace H] in
theorem dim_proj (V : Submodule ℂ H) : dimR V.starProjection = finrank ℂ V := by
  unfold dimR
  rw [V.range_starProjection]

theorem level_forced {V : Submodule ℂ H} {x : Data H}
    (h : dist (sample V) (output x) < 1) : level x = finrank ℂ V := by
  rw [Prod.dist_eq, max_lt_iff] at h
  dsimp only [sample] at h
  rw [← V.starProjection_orthogonal'] at h
  have a := nearby (sq_proj Vᗮ) h.1
  have b := nearby (sq_proj V) h.2
  have c : dimR (output x).1 + level x ≤ finrank ℂ H :=
    rank_pair x.property.1
  have d : dimR (output x).2 ≤ level x := range_retraction x.property.2.1
  rw [dim_proj] at a b
  have e := V.finrank_add_finrank_orthogonal
  omega


def gram (y : Pair H) : Op H := star y.1 * y.1 + y.2 * star y.2

def liftM (y : Pair H) : Op H := Ring.inverse (gram y) * (y.2 * star y.2)

omit [FiniteDimensional ℂ H] in
theorem gram_cont : Continuous (gram (H := H)) :=
  (continuous_fst.star.mul continuous_fst).add (continuous_snd.mul continuous_snd.star)

omit [FiniteDimensional ℂ H] in
theorem lift_cont {y : Pair H} (hy : IsUnit (gram y)) :
    ContinuousAt (liftM (H := H)) y := by
  have hv : ContinuousAt Ring.inverse (gram y) := NormedRing.inverse_continuousAt hy.unit
  exact (hv.comp gram_cont.continuousAt).mul
    (continuous_snd.mul continuous_snd.star).continuousAt

omit [FiniteDimensional ℂ H] in
theorem gram_lift {y : Pair H} (hy : IsUnit (gram y)) :
    gram y * liftM y = y.2 * star y.2 := by
  rw [liftM, ← mul_assoc, Ring.mul_inverse_cancel _ hy, one_mul]

omit [FiniteDimensional ℂ H] in
theorem lift_valid {y : Pair H} (hz : y.1 * y.2 = 0) (hy : IsUnit (gram y)) :
    y.1 * liftM y = 0 ∧ liftM y * y.2 = y.2 ∧ liftM y * liftM y = liftM y ∧
      star (liftM y) = liftM y := by
  have a := gram_lift hy
  have b : liftM y * y.2 = y.2 := by
    apply hy.mul_left_cancel
    rw [← mul_assoc, a]
    unfold gram
    rw [add_mul, mul_assoc (star _), hz, mul_zero, zero_add]
  have c : liftM y * gram y = y.2 * star y.2 := by
    have h : gram y * y.2 = (y.2 * star y.2) * y.2 := by
      unfold gram
      rw [add_mul, mul_assoc (star _), hz, mul_zero, zero_add]
    have hs := congrArg star h
    have self : star (gram y) = gram y := by simp [gram]
    rw [star_mul, self, star_mul, star_mul, star_star] at hs
    apply hy.mul_left_cancel
    rw [← mul_assoc, a, mul_assoc, hs, ← mul_assoc (gram _), h]
    simp only [mul_assoc]
  have d : star (liftM y) = liftM y := by
    apply hy.mul_left_cancel
    have self : star (gram y) = gram y := by simp [gram]
    have hs := congrArg star c
    rw [star_mul, self, star_mul, star_star] at hs
    exact hs.trans a.symm
  refine ⟨?_, b, ?_, d⟩
  · apply hy.mul_right_cancel
    rw [mul_assoc, c, ← mul_assoc, hz, zero_mul, zero_mul]
  · apply hy.mul_right_cancel
    rw [mul_assoc, c, ← mul_assoc, b]

omit [FiniteDimensional ℂ H] in
theorem lift_recovers {x : Data H} (hu : IsUnit (gram (output x))) :
    liftM (output x) = mark x := by
  have h₁ : (output x).1 * mark x = 0 := x.property.1
  have h₂ : mark x * (output x).2 = (output x).2 := x.property.2.1
  have h₃ : star (mark x) = mark x := x.property.2.2.2
  have eq := congrArg star h₂
  rw [star_mul, h₃] at eq
  apply hu.mul_left_cancel
  rw [gram_lift hu]
  unfold gram
  rw [add_mul, mul_assoc, h₁, mul_zero, zero_add, mul_assoc, eq]

omit [FiniteDimensional ℂ H] in
theorem open_good {x : Data H} (hu : IsUnit (gram (output x))) :
    x ∈ openLocus output := by
  intro U hU
  obtain ⟨V,hV,hVU⟩ := (mem_nhds_induced (fun z : Data H => z.val) x U).mp hU
  have hc : ContinuousAt (fun y : Pair H => (y, liftM y)) (output x) :=
    continuousAt_id.prodMk (lift_cont hu)
  have hh : (output x, liftM (output x)) = x.val := by rw [lift_recovers hu]; rfl
  have ht : ∀ᶠ y in 𝓝 (output x), (y, liftM y) ∈ V :=
    hc (show V ∈ 𝓝 (output x, liftM (output x)) by rwa [hh])
  have hclosed : IsClosed {z : Pair H | z.1 * z.2 = 0} :=
    isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  have he : closure (Set.range (output (H := H))) ⊆ {z : Pair H | z.1 * z.2 = 0} :=
    closure_minimal (Set.range_subset_iff.mpr legal) hclosed
  have hu' : ∀ᶠ y in 𝓝 (output x), IsUnit (gram y) :=
    gram_cont.continuousAt (x := output x) (Units.isOpen.mem_nhds hu)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ht, nhdsWithin_le_nhds hu']
    with y h h1 h2
  exact ⟨⟨(y,liftM y),lift_valid (he h) h2⟩,hVU h1,rfl⟩

omit [FiniteDimensional ℂ H] in
theorem robust_good {x : Data H} (hu : IsUnit (gram (output x))) :
    x ∈ robustLocus output := by
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset
    (((gram_cont.comp output_cont).continuousAt (x := x)) (Units.isOpen.mem_nhds hu))
    (fun _ h => open_good h)

def picked (V : Submodule ℂ H) : Data H :=
  ⟨(sample V,V.starProjection),
    by simp only [sample, sub_mul, one_mul, sq_proj, sub_self],
    sq_proj V, sq_proj V, (isSelfAdjoint_starProjection V).star_eq⟩

theorem selected (V : Submodule ℂ H) : picked V ∈ robustLocus output := by
  apply robust_good
  change IsUnit (gram (sample V))
  have h : star V.starProjection = V.starProjection :=
    (isSelfAdjoint_starProjection V).star_eq
  simp only [gram, sample, star_sub, star_one, h, mul_sub, sub_mul, one_mul,
    mul_one, sq_proj, sub_self, sub_zero, sub_add_cancel]
  exact isUnit_one

theorem exact_image :
    Set.range (output (H := H)) = {y : Pair H | y.1 * y.2 = 0} := by
  apply Set.Subset.antisymm (Set.range_subset_iff.mpr legal)
  intro y h
  let V := LinearMap.ker y.1.toLinearMap
  have a : y.1 * V.starProjection = 0 := by
    ext x
    exact V.starProjection_apply_mem x
  have b : V.starProjection * y.2 = y.2 := by
    ext x
    apply Submodule.starProjection_eq_self_iff.mpr
    exact DFunLike.congr_fun (show y.1 * y.2 = 0 from h) x
  exact ⟨⟨(y,V.starProjection),a,b,sq_proj V,(isSelfAdjoint_starProjection V).star_eq⟩,rfl⟩

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem subspace_at {k : ℕ} (h : k ≤ finrank ℂ H) :
    ∃ V : Submodule ℂ H, finrank ℂ V = k := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank h
  exact ⟨Submodule.span ℂ (Set.range v), by rw [finrank_span_eq_card hv, Fintype.card_fin]⟩

end PairExtension
