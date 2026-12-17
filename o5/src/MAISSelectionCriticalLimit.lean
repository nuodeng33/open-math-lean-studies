module

public import MAISSelectionEnergy
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# Closed graph and critical limits for the actual MAIS Clarke flow

The reachable covectors are the gradients of masks whose strict regions
accumulate at the parameter. These masks retain exactly the attainable
branches, including at simultaneous ReLU ties.
-/

open Filter MeasureTheory Set
open scoped BigOperators Interval NNReal Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionEnergy

namespace MAIS.SelectionCriticalLimit

noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [Group G]

abbrev Cov (I G : Type*) [Fintype I] [Fintype G] := Params I G →L[ℝ] ℝ

/-- The open parameter region where every gate has the strict sign of the mask. -/
def strictRegion (b : GateMask I G) : Set (Params I G) :=
  {p | ∀ i a c, if b i a c then 0 < gate p i a c else gate p i a c < 0}

omit [Fintype I] [Fintype G] [Group G] in
private theorem continuous_gate (i : I) (a c : G) : Continuous (fun p : Params I G => gate p i a c) := by
  unfold gate
  fun_prop

omit [Group G] in
private theorem isOpen_strictRegion (b : GateMask I G) : IsOpen (strictRegion b) := by
  let A (k : I × G × G) : Set (Params I G) :=
    {p | if b k.1 k.2.1 k.2.2 then 0 < gate p k.1 k.2.1 k.2.2
      else gate p k.1 k.2.1 k.2.2 < 0}
  have heq : strictRegion b = ⋂ k, A k := by
    ext p
    simp only [strictRegion, mem_setOf_eq, mem_iInter, A]
    exact ⟨fun h k => h k.1 k.2.1 k.2.2, fun h i a c => h (i,a,c)⟩
  rw [heq]
  apply isOpen_iInter_of_finite
  rintro ⟨i, a, c⟩
  rcases h : b i a c <;> simp only [A, h, Bool.false_eq_true, if_false, if_true]
  · exact isOpen_lt (continuous_gate i a c) continuous_const
  · exact isOpen_lt continuous_const (continuous_gate i a c)

omit [Group G] [Fintype G] [Fintype I] in
private theorem closedAt_of_mem_strictRegion {b : GateMask I G} {p : Params I G}
    (hp : p ∈ strictRegion b) : ClosedAt b p := by
  intro i a c
  have h := hp i a c
  cases hc : b i a c
  · exact (show gate p i a c < 0 by simpa only [hc, Bool.false_eq_true, if_false] using h).le
  · exact (show 0 < gate p i a c by simpa only [hc, if_true] using h).le

omit [Group G] [Fintype G] [Fintype I] in
private theorem convex_closedRegion (b : GateMask I G) :
    Convex ℝ {p : Params I G | ClosedAt b p} := by
  intro p hp q hq u w hu hw _ i a c
  have h₁ := hp i a c
  have h₂ := hq i a c
  have heq : gate (u • p + w • q) i a c = u * gate p i a c + w * gate q i a c := by
    simp [gate, smul_eq_mul]
    ring
  change if b i a c then 0 ≤ gate (u • p + w • q) i a c
    else gate (u • p + w • q) i a c ≤ 0
  rw [heq]
  cases hc : b i a c
  · simp only [hc, Bool.false_eq_true, if_false] at h₁ h₂ ⊢
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu h₁) (mul_nonpos_of_nonneg_of_nonpos hw h₂)
  · simp only [hc, if_true] at h₁ h₂ ⊢
    exact add_nonneg (mul_nonneg hu h₁) (mul_nonneg hw h₂)

private def shift : Params I G := (fun _ _ => 1, 0, 0)

omit [Group G] [Fintype G] [Fintype I] in
private theorem gate_shift (i : I) (a c : G) : gate (shift : Params I G) i a c = 1 := by
  simp [gate, shift]

omit [Group G] in
/-- The canonical mask at any parameter is approachable by strict parameters
with that same mask: raise every first input coordinate by a small amount. -/
theorem mem_closure_strictRegion_maskAt (p : Params I G) :
    p ∈ closure (strictRegion (maskAt p)) := by
  let q (t : ℝ) := p + t • shift
  have hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have hc : Continuous q := by dsimp [q]; fun_prop
    simpa [q] using (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (q 0)))
  have hg (k : I × G × G) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      if maskAt p k.1 k.2.1 k.2.2 then 0 < gate (q t) k.1 k.2.1 k.2.2
      else gate (q t) k.1 k.2.1 k.2.2 < 0 := by
    rcases k with ⟨i,a,c⟩
    have he (t : ℝ) : gate (q t) i a c = gate p i a c + t := by
      simp [q, gate_add_smul, gate_shift]
    by_cases h : 0 ≤ gate p i a c
    · simp only [maskAt, h, decide_true, if_true]
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [he]
      exact add_pos_of_nonneg_of_pos h (mem_Ioi.mp ht)
    · simp only [maskAt, h, decide_false, Bool.false_eq_true, if_false]
      have hh : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < -gate p i a c := by
        exact nhdsWithin_le_nhds (Iio_mem_nhds (neg_pos.mpr (lt_of_not_ge h)))
      filter_upwards [hh] with t ht
      rw [he]
      linarith
  have hh := (Filter.eventually_all_finite (Set.finite_univ (α := I × G × G))).2
    (fun k _ => hg k)
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), q t ∈ strictRegion (maskAt p) := by
    filter_upwards [hh] with t ht i a c
    exact ht (i,a,c) (mem_univ _)
  exact isClosed_closure.mem_of_tendsto hq (hmem.mono fun _ h => subset_closure h)

private theorem objective_eq_frozen_of_closedAt (rate : ℝ) (b : GateMask I G) (p : Params I G)
    (hp : ClosedAt b p) : objective rate p = frozenObjective rate b p := by
  unfold objective decayObjective networkCrossEntropy frozenObjective normSq
  rw [frozen_eq_raw _ _ hp]
  rfl

private def faceDeriv (rate : ℝ) (b : GateMask I G) (p : Params I G) : Cov I G :=
  fderiv ℝ (frozenObjective rate b) p

private theorem continuous_faceDeriv (rate : ℝ) (b : GateMask I G) :
    Continuous (faceDeriv rate b) :=
  (smooth_frozenObjective rate b).continuous_fderiv (by simp)

private theorem hasFDerivAt_of_mem_strictRegion (rate : ℝ) (b : GateMask I G) (p : Params I G)
    (hp : p ∈ strictRegion b) :
    HasFDerivAt (objective rate) (faceDeriv rate b p) p := by
  have h := ((smooth_frozenObjective rate b).differentiable (by simp) p).hasFDerivAt
  apply h.congr_of_eventuallyEq
  filter_upwards [(isOpen_strictRegion b).mem_nhds hp] with q hq
  exact objective_eq_frozen_of_closedAt rate b q (closedAt_of_mem_strictRegion hq)

/-- At an actual differentiability point, even one with ties, the derivative
is that of the canonical frozen mask. -/
private theorem hasFDerivAt_eq_canonical (rate : ℝ) (p : Params I G) (L : Cov I G)
    (hp : HasFDerivAt (objective rate) L p) : L = faceDeriv rate (maskAt p) p := by
  let b := maskAt p
  let S : Set (Params I G) := {q | ClosedAt b q}
  obtain ⟨q, hq⟩ := closure_nonempty_iff.mp
    (show (closure (strictRegion b)).Nonempty from ⟨p, mem_closure_strictRegion_maskAt p⟩)
  have hS : (interior S).Nonempty := by
    refine ⟨q, ?_⟩
    exact interior_maximal (fun _ h => closedAt_of_mem_strictRegion h)
      (isOpen_strictRegion b) hq
  have hu := uniqueDiffOn_convex (convex_closedRegion b) hS p (closedAt_maskAt p)
  have hD : HasFDerivWithinAt (frozenObjective rate b) (faceDeriv rate b p) S p :=
    ((smooth_frozenObjective rate b).differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt
  exact hu.eq hp.hasFDerivWithinAt (hD.congr
    (fun q hq => objective_eq_frozen_of_closedAt rate b q hq)
    (objective_eq_frozen_of_closedAt rate b p (closedAt_maskAt p)))

omit [Group G] in
private theorem exists_frequent_mask (x : ℕ → Params I G) :
    ∃ b : GateMask I G, ∃ᶠ n in atTop, maskAt (x n) = b := by
  classical
  by_contra! h
  have he : ∀ b : GateMask I G, ∀ᶠ n in atTop, maskAt (x n) ≠ b := by
    simpa [Filter.Frequently] using h
  have hn := (Filter.eventually_all_finite (Set.finite_univ (α := GateMask I G))).2
    (fun b _ => he b)
  obtain ⟨_, hf⟩ := (hn.mono (fun n h' => h' (maskAt (x n)) (Set.mem_univ _) rfl)).exists
  exact hf

/-- Exact reachable covectors, with the admissibility of every mask certified
by strict points approaching the specified parameter. -/
theorem mem_reachable_iff (rate : ℝ) (p : Params I G) (L : Cov I G) :
    L ∈ reachable rate p ↔
      ∃ b : GateMask I G, p ∈ closure (strictRegion b) ∧
        L = fderiv ℝ (frozenObjective rate b) p := by
  constructor
  · rintro ⟨x, D, hx, hD, hd⟩
    obtain ⟨b, hb⟩ := exists_frequent_mask x
    let U : Set ℕ := {n | maskAt (x n) = b}
    let l : Filter ℕ := atTop ⊓ 𝓟 U
    haveI : NeBot l := frequently_mem_iff_neBot.mp hb
    have hx' := hx.mono_left (inf_le_left : l ≤ atTop)
    have hD' := hD.mono_left (inf_le_left : l ≤ atTop)
    have hb' : ∀ᶠ n in l, maskAt (x n) = b :=
      (eventually_inf_principal.mpr (.of_forall fun _ hn => hn) :
        ∀ᶠ n in l, maskAt (x n) = b)
    have hClose : p ∈ closure (strictRegion b) := isClosed_closure.mem_of_tendsto hx'
      (hb'.mono fun n hn => hn ▸ mem_closure_strictRegion_maskAt (x n))
    have hEq : D =ᶠ[l] (fun n => faceDeriv rate b (x n)) := by
      filter_upwards [hb'] with n hn
      rw [← hn]
      exact hasFDerivAt_eq_canonical rate (x n) (D n) (hd n)
    have hGrad := ((continuous_faceDeriv rate b).tendsto p).comp hx'
    exact ⟨b, hClose, tendsto_nhds_unique (hD'.congr' hEq) hGrad⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp hb
    refine ⟨x, fun n => faceDeriv rate b (x n), ht, ?_, ?_⟩
    · exact ((continuous_faceDeriv rate b).tendsto p).comp ht
    · intro n
      exact hasFDerivAt_of_mem_strictRegion rate b (x n) (hx n)

private theorem convexHull_range_eq_sum {J E : Type*} [Fintype J] [AddCommGroup E]
    [Module ℝ E] (f : J → E) :
    convexHull ℝ (range f) =
      (fun w : J → ℝ => ∑ j, w j • f j) '' stdSimplex ℝ J := by
  classical
  let L : (J → ℝ) →ₗ[ℝ] E := ∑ j, (LinearMap.proj (R := ℝ) j).smulRight (f j)
  have hL (w : J → ℝ) : L w = ∑ j, w j • f j := by
    simp [L, LinearMap.sum_apply]
  have hr : L '' range (fun j : J => Pi.single j (1 : ℝ)) = range f := by
    rw [← range_comp]
    congr 1
    funext j
    simp [hL, Pi.single_apply, Finset.sum_ite_eq', ite_smul]
  rw [← hr, ← LinearMap.image_convexHull, convexHull_rangle_single_eq_stdSimplex]
  exact congrArg (fun f : (J → ℝ) → E => f '' stdSimplex ℝ J) (funext hL)

private theorem isClosed_faceConvexGraph (rate : ℝ) (M : Finset (GateMask I G)) :
    IsClosed {z : Params I G × Cov I G |
      (∀ b : M, z.1 ∈ closure (strictRegion b.1)) ∧
      z.2 ∈ convexHull ℝ (range (fun b : M => faceDeriv rate b.1 z.1))} := by
  let E := Params I G × Cov I G
  let W := ↥(stdSimplex ℝ M)
  let good (z : E) := ∀ b : M, z.1 ∈ closure (strictRegion b.1)
  let value (z : E × W) : Cov I G := ∑ b : M, z.2.1 b • faceDeriv rate b.1 z.1.1
  have hgood : IsClosed {z : E | good z} := by
    have heq : {z : E | good z} =
        ⋂ b : M, (Prod.fst : E → Params I G) ⁻¹' closure (strictRegion b.1) := by
      ext z
      simp [good]
    rw [heq]
    exact isClosed_iInter fun _ => isClosed_closure.preimage continuous_fst
  have hvalue : Continuous value := by
    apply continuous_finsetSum
    intro b _
    exact (((continuous_apply b).comp continuous_subtype_val).comp continuous_snd).smul
      ((continuous_faceDeriv rate b.1).comp (continuous_fst.comp continuous_fst))
  let A : Set (E × W) := {z | good z.1} ∩ {z | value z = z.1.2}
  have hA : IsClosed A := (hgood.preimage continuous_fst).inter
    (isClosed_eq hvalue (continuous_snd.comp continuous_fst))
  have hProj := isClosedMap_fst_of_compactSpace A hA
  convert hProj using 1
  ext z
  change good z ∧ z.2 ∈ _ ↔ z ∈ Prod.fst '' A
  rw [convexHull_range_eq_sum]
  constructor
  · rintro ⟨hz, w, hw, he⟩
    exact ⟨(z, ⟨w, hw⟩), ⟨hz, he⟩, rfl⟩
  · rintro ⟨⟨z', w⟩, ⟨hz, hw⟩, rfl⟩
    exact ⟨hz, w.1, w.2, hw⟩

/-- Every parameter fiber is already a compact convex hull of finitely many
attainable mask gradients. -/
theorem clarke_eq_convexHull_reachable (rate : ℝ) (p : Params I G) :
    clarke rate p = convexHull ℝ (reachable rate p) := by
  have hf : (reachable rate p).Finite := by
    apply (finite_range (fun b : GateMask I G => faceDeriv rate b p)).subset
    intro L hL
    obtain ⟨b, _, hb⟩ := (mem_reachable_iff rate p L).mp hL
    exact ⟨b, hb.symm⟩
  exact (hf.isClosed_convexHull (𝕜 := ℝ)).closure_eq

/-- The graph of the actual Clarke subdifferential is closed, with no enlarged
set of impossible masks at a boundary. -/
theorem isClosed_clarke_graph (rate : ℝ) :
    IsClosed {z : Params I G × Cov I G | z.2 ∈ clarke rate z.1} := by
  classical
  let S (z : Params I G × Cov I G) (M : Finset (GateMask I G)) :=
    (∀ b : M, z.1 ∈ closure (strictRegion b.1)) ∧
      z.2 ∈ convexHull ℝ (range (fun b : M => faceDeriv rate b.1 z.1))
  have heq : {z : Params I G × Cov I G | z.2 ∈ clarke rate z.1} =
      ⋃ M : Finset (GateMask I G), {z | S z M} := by
    ext z
    simp only [mem_setOf_eq, mem_iUnion, clarke_eq_convexHull_reachable]
    constructor
    · intro hz
      let M := Finset.univ.filter (fun b => z.1 ∈ closure (strictRegion b))
      have hM (b : GateMask I G) : b ∈ M ↔ z.1 ∈ closure (strictRegion b) := by simp [M]
      refine ⟨M, fun b => (hM b.1).mp b.2, convexHull_mono ?_ hz⟩
      intro L hL
      obtain ⟨b, hb, hb'⟩ := (mem_reachable_iff rate z.1 L).mp hL
      exact ⟨⟨b, (hM b).mpr hb⟩, hb'.symm⟩
    · rintro ⟨M, hM, hz⟩
      apply convexHull_mono _ hz
      rintro _ ⟨b, rfl⟩
      exact (mem_reachable_iff rate z.1 _).mpr ⟨b.1, hM b, rfl⟩
  rw [heq]
  exact isClosed_iUnion_of_finite (isClosed_faceConvexGraph rate)

omit [Group G] in
private theorem continuous_euclideanCovector :
    Continuous (euclideanCovector : Params I G → Cov I G) := by
  unfold euclideanCovector
  fun_prop

omit [Group G] in
@[simp] private theorem euclideanCovector_zero :
    euclideanCovector (0 : Params I G) = 0 := by
  simp [euclideanCovector]

/-- Near a noncritical parameter, a Clarke velocity has uniformly positive
squared Euclidean speed. -/
theorem speed_gap_of_not_critical (rate : ℝ) (p : Params I G) (hp : 0 ∉ clarke rate p) :
    ∃ r > 0, ∃ c > 0, ∀ q v : Params I G, dist q p < r →
      -euclideanCovector v ∈ clarke rate q → c ≤ normSq v := by
  let S : Set (Params I G × Params I G) :=
    {z | -euclideanCovector z.2 ∈ clarke rate z.1}
  have hS : IsClosed S := by
    have hc : Continuous (fun z : Params I G × Params I G => (z.1, -euclideanCovector z.2)) :=
      continuous_fst.prodMk (continuous_euclideanCovector.comp continuous_snd).neg
    exact (isClosed_clarke_graph rate).preimage hc
  have hn : (p, (0 : Params I G)) ∈ Sᶜ := by simpa [S] using hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl (p, 0) hn
  refine ⟨r, hr, r ^ 2, sq_pos_of_pos hr, fun q v hqp hv => ?_⟩
  by_contra! h
  have hvsmall : ‖v‖ < r := by
    by_contra! hr'
    have hsq := (pow_le_pow_left₀ hr.le hr' 2).trans (norm_sq_le_normSq v)
    exact (not_lt_of_ge hsq) h
  have hmem : (q, v) ∈ Metric.ball (p, (0 : Params I G)) r := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff]
    exact ⟨hqp, hvsmall⟩
  exact hball hmem hv

theorem objective_nonneg {rate : ℝ} (hrate : 0 ≤ rate) (p : Params I G) :
    0 ≤ objective rate p := by
  have hce : 0 ≤ networkCrossEntropy p.1 p.2.1 p.2.2 := by
    unfold networkCrossEntropy tableMean
    exact div_nonneg (Finset.sum_nonneg (fun a _ => Finset.sum_nonneg
      (fun b _ => crossEntropy_nonneg _ _))) (sq_nonneg _)
  exact add_nonneg hce (mul_nonneg hrate (normSq_nonneg p))

/-- Exact energy dissipation makes the true objective antitone along the
forward trajectory. -/
theorem objective_antitone_of_integral_velocity (rate T : ℝ) (x v : ℝ → Params I G)
    (hx : ContinuousOn x (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt x (v t) t)
    (hflow : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (x t))
    (hFTC : ∀ u z, T ≤ u → u ≤ z → (∫ t in u..z, v t) = x z - x u) :
    AntitoneOn (fun t => objective rate (x t)) (Ici T) := by
  intro a ha b _ hab
  obtain ⟨_, hEq⟩ := integral_energy_of_integral_velocity rate T x v hx hvel hflow ha hab
    (fun u z hu _ huz => hFTC u z (ha.trans hu.1) huz)
  have hpos := intervalIntegral.integral_nonneg (μ := volume) hab (fun t _ => normSq_nonneg (v t))
  rw [hEq] at hpos
  exact sub_nonneg.mp hpos

/-- Finite squared-speed dissipation gives uniform continuity on the whole
forward time domain. -/
theorem uniformContinuousOn_of_integral_velocity (rate T : ℝ) (x v : ℝ → Params I G)
    (hx : ContinuousOn x (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt x (v t) t)
    (hflow : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (x t))
    (hFTC : ∀ u z, T ≤ u → u ≤ z → (∫ t in u..z, v t) = x z - x u)
    (hrate : 0 ≤ rate) : UniformContinuousOn x (Ici T) := by
  let e (t : ℝ) := objective rate (x t)
  have he₀ : 0 ≤ e T := objective_nonneg hrate _
  have hanti := objective_antitone_of_integral_velocity rate T x v hx hvel hflow hFTC
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  let k := ε / (2 * (e T + 1))
  have hk : 0 < k := by dsimp [k]; positivity
  have hkE : k * (e T + 1) = ε / 2 := by dsimp [k]; field_simp
  let δ := (ε / 2) * k
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hbound (w : Params I G) : ‖w‖ ≤ k * normSq w + 1 / k := by
    by_cases hw : ‖w‖ ≤ 1 / k
    · have h := mul_nonneg hk.le (normSq_nonneg w)
      linarith
    have h : 1 ≤ k * ‖w‖ := by
      have hh := (div_le_iff₀ hk).mp (le_of_not_ge hw)
      simpa [mul_comm] using hh
    have h' := mul_le_mul_of_nonneg_right h (norm_nonneg w)
    rw [one_mul, mul_assoc, ← pow_two] at h'
    have h'' := mul_le_mul_of_nonneg_left (norm_sq_le_normSq w) hk.le
    linarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hk.le]
  have seg {a b : ℝ} (ha : T ≤ a) (hab : a ≤ b) (hclose : dist a b < δ) :
      dist (x a) (x b) < ε := by
    obtain ⟨hint, hE⟩ := integral_energy_of_integral_velocity rate T x v hx hvel hflow ha hab
      (fun u z hu _ huz => hFTC u z (ha.trans hu.1) huz)
    have hdom : IntervalIntegrable (fun t => k * normSq (v t) + 1 / k) volume a b :=
      (hint.const_mul k).add (intervalIntegrable_const (c := 1 / k))
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le hab
      (ae_of_all volume fun t _ => hbound (v t)) hdom
    rw [hFTC a b ha hab, ← dist_eq_norm, intervalIntegral.integral_add (hint.const_mul k)
      (intervalIntegrable_const (c := 1 / k)), intervalIntegral.integral_const_mul, hE,
      intervalIntegral.integral_const] at hbnd
    change dist (x b) (x a) ≤ k * (e a - e b) + (b - a) * (1 / k) at hbnd
    have hfirst : k * (e a - e b) ≤ ε / 2 := by
      rw [← hkE]
      apply mul_le_mul_of_nonneg_left _ hk.le
      have h₁ : e a ≤ e T := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha) ha
      have h₂ : 0 ≤ e b := objective_nonneg hrate _
      linarith
    have hsecond : (b - a) * (1 / k) < ε / 2 := by
      rw [show (b - a) * (1 / k) = (b - a) / k by ring, div_lt_iff₀ hk]
      simpa [δ, dist_comm a b, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)] using hclose
    rw [dist_comm (x a)]
    linarith
  refine ⟨δ, hδ, ?_⟩
  intro a ha b hb hclose
  rcases le_total a b with hab | hba
  · exact seg ha hab hclose
  · rw [dist_comm]
    exact seg hb hba (by rwa [dist_comm])

/-- Every parameter visited arbitrarily closely at arbitrarily late times is
Clarke critical. A visit to a neighborhood of a noncritical point would force
a fixed loss of energy even arbitrarily late in the trajectory. -/
theorem critical_of_cluster_of_integral_velocity (rate T : ℝ) (x v : ℝ → Params I G)
    (hx : ContinuousOn x (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt x (v t) t)
    (hflow : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (x t))
    (hFTC : ∀ u z, T ≤ u → u ≤ z → (∫ t in u..z, v t) = x z - x u)
    (hrate : 0 ≤ rate) {p : Params I G}
    (hp : ∀ R > 0, ∀ A : ℝ, ∃ t ≥ A, dist (x t) p < R) :
    0 ∈ clarke rate p := by
  by_contra hn
  obtain ⟨r, hr, c, hc, hgap⟩ := speed_gap_of_not_critical rate p hn
  have hUc := uniformContinuousOn_of_integral_velocity rate T x v hx hvel hflow hFTC hrate
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hUc (r / 2) (half_pos hr)
  let e (t : ℝ) := objective rate (x t)
  let es := e '' Ici T
  have heBound : BddBelow es := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact objective_nonneg hrate (x t)
  have heNonempty : es.Nonempty := ⟨e T, T, mem_Ici.mpr le_rfl, rfl⟩
  have hδc : 0 < δ / 2 * c := mul_pos (half_pos hδ) hc
  obtain ⟨_, ⟨A, hTA, rfl⟩, hA⟩ := exists_lt_of_csInf_lt heNonempty
    (lt_add_of_pos_right (sInf es) hδc)
  obtain ⟨a, ha, hap⟩ := hp (r / 2) (half_pos hr) (max (T + 1) A)
  have hTa : T < a := (lt_add_one T).trans_le ((le_max_left _ _).trans ha)
  have hAa : A ≤ a := (le_max_right _ _).trans ha
  let b := a + δ / 2
  have hab : a ≤ b := le_add_of_nonneg_right (half_pos hδ).le
  have hanti := objective_antitone_of_integral_velocity rate T x v hx hvel hflow hFTC
  have hEa : e a ≤ e A := hanti hTA hTa.le hAa
  have hEb : sInf es ≤ e b := csInf_le heBound ⟨b, hTa.le.trans hab, rfl⟩
  obtain ⟨hint, hEid⟩ := integral_energy_of_integral_velocity rate T x v hx hvel hflow hTa.le hab
    (fun u z hu _ huz => hFTC u z (hTa.le.trans hu.1) huz)
  have hlow : (fun _ : ℝ => c) ≤ᵐ[volume.restrict (Icc a b)] fun t => normSq (v t) := by
    change ∀ᵐ t ∂volume.restrict (Icc a b), c ≤ normSq (v t)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hflow] with t ht hti
    have hTt := hTa.trans_le hti.1
    have hdist : dist t a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hti.1)]
      dsimp [b] at hti
      linarith [hti.2]
    have hxt : dist (x t) (x a) < r / 2 := hδ' t hTt.le a hTa.le hdist
    have hxtp : dist (x t) p < r := by linarith [dist_triangle (x t) (x a) p]
    exact hgap (x t) (v t) hxtp (ht hTt)
  have hmono :=
    intervalIntegral.integral_mono_ae_restrict hab (intervalIntegrable_const (c := c)) hint hlow
  rw [intervalIntegral.integral_const, hEid] at hmono
  change (a + δ / 2 - a) * c ≤ e a - e b at hmono
  rw [add_sub_cancel_left] at hmono
  linarith

/-- In particular, a convergent forward Clarke trajectory converges to a
critical point. -/
theorem critical_of_tendsto_of_integral_velocity (rate T : ℝ) (x v : ℝ → Params I G)
    (hx : ContinuousOn x (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt x (v t) t)
    (hflow : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (x t))
    (hFTC : ∀ u z, T ≤ u → u ≤ z → (∫ t in u..z, v t) = x z - x u)
    (hrate : 0 ≤ rate) {p : Params I G} (hp : Tendsto x atTop (𝓝 p)) :
    0 ∈ clarke rate p := by
  apply critical_of_cluster_of_integral_velocity rate T x v hx hvel hflow hFTC hrate
  intro R hR A
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hp.eventually (Metric.ball_mem_nhds p hR))
  exact ⟨max A B, le_max_left _ _, hB _ (le_max_right _ _)⟩

/-- With positive decay every trajectory stays in its compact initial sublevel
and admits a sequence tending to infinity whose parameters converge to a
Clarke-critical point. -/
theorem exists_critical_cluster_of_integral_velocity (rate T : ℝ) (x v : ℝ → Params I G)
    (hx : ContinuousOn x (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt x (v t) t)
    (hflow : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (x t))
    (hFTC : ∀ u z, T ≤ u → u ≤ z → (∫ t in u..z, v t) = x z - x u)
    (hrate : 0 < rate) :
    ∃ (p : Params I G) (τ : ℕ → ℝ), Tendsto τ atTop atTop ∧
      Tendsto (x ∘ τ) atTop (𝓝 p) ∧ 0 ∈ clarke rate p := by
  let S := {p : Params I G | objective rate p ≤ objective rate (x T)}
  have hS : IsCompact S := isCompact_decayObjective_sublevel hrate (objective rate (x T))
  have hanti := objective_antitone_of_integral_velocity rate T x v hx hvel hflow hFTC
  let y (n : ℕ) := x (T + n)
  have hyS (n : ℕ) : y n ∈ S := by
    have hT : T ≤ T + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
    exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT) hT
  obtain ⟨p, _, φ, hφ, hlim⟩ := hS.tendsto_subseq hyS
  let τ (n : ℕ) := T + (φ n : ℝ)
  have hτ : Tendsto τ atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hp : Tendsto (x ∘ τ) atTop (𝓝 p) := hlim
  refine ⟨p, τ, hτ, hp, ?_⟩
  apply critical_of_cluster_of_integral_velocity rate T x v hx hvel hflow hFTC hrate.le
  intro R hR A
  obtain ⟨n, hn, hnt⟩ := ((hτ.eventually (eventually_ge_atTop A)).and
    (hp.eventually (Metric.ball_mem_nhds p hR))).exists
  exact ⟨τ n, hn, hnt⟩

#print axioms mem_closure_strictRegion_maskAt
#print axioms mem_reachable_iff
#print axioms clarke_eq_convexHull_reachable
#print axioms isClosed_clarke_graph
#print axioms speed_gap_of_not_critical
#print axioms critical_of_tendsto_of_integral_velocity
#print axioms objective_antitone_of_integral_velocity
#print axioms uniformContinuousOn_of_integral_velocity
#print axioms critical_of_cluster_of_integral_velocity
#print axioms exists_critical_cluster_of_integral_velocity

end
end MAIS.SelectionCriticalLimit
