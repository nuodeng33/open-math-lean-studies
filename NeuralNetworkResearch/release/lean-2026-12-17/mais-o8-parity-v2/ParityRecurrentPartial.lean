import ParityVisible

/-!
Local analysis of a single recurrent or uniquely tied gate.

This module uses the actual two-mask dynamics from ParityVisible.
The auxiliary calculations preserve the order of the physical steps.
The proof distinguishes local trapping from the classification of
general nonperiodic trajectories.

Closed here:
* parity-sampled finite-time absolute continuity transfers any countable
  local null-trap certificates to a.e. exclusion for the actual two-mask tail;
* admitted balanced zero-readout states are fixed by their frozen maps;
  the actual two-step strict derivative composes in D_M2·D_M1 order;
* a nonsymmetric strict derivative with separated slow-norm/fast-conorm
  coordinates gives such a local trap, via a closed forbidden cone, and
  continuous linear coordinate change transfers it;
* the actual-order 3x3 normal-form product has a characteristic root > 1
  for x,z ≠ 0; this is a linear-algebra fragment, not an assertion of
  diagonalizability or a certificate for switched nonperiodic trajectories;
* a unique limiting tie makes the late mask either live(U) or its insertion,
  and both masks admit the endpoint;
* the modular arithmetic needed to rule out parallel gradients in the
  unique-tie, strict-top branch.

Modular application (classical bridge, not asserted as a Lean theorem here):
Let M = live(U), let X be the unique tied (1,p_X,c_X), and assume the
strictly active top count N is positive (VisibleEnd at energy ≤47/η).
The projected coordinates c - c_X*const and p - p_X*const of a
putatively parallel weighted gradient must vanish. With the exact
base_weight of ParityRay and positive top labels this makes 1361 divide
N*(827-c_X) via weighted_top_mod. With 1 ≤ N ≤ 827 it follows c_X=827.
A strict active top excludes a zero p coefficient (the value at the
tied top is zero). Thus active top p values are precisely the integer
interval on one side of p_X inside [0,826]; their signed displacement
sum is ±N*(N+1)/2. The second projection then makes 1361 divide
N*(N+1), impossible by unique_tie_mod_exclude. This excludes parallelism
without sector enumeration or any possible zero-slope conclusion.

Still open in this artifact: assembling the actual derivative's three-plane
geometry with the adapted real spectral splitting/conorm certificate (the cubic
root alone does not supply that certificate), proving the two finite
geometric projection equations inside Lean, and excluding nonperiodic
unique-tie tails in the zero/opposite/same-sign cases of the pinned
ONE-RECURRENT-GATE.md and linked arguments. The requested eventual-a.e.
second tied gate is not proved here.
-/



noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology

namespace MAIS.Cone
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω]
  {ν : Measure Ω} {X : ℕ → Ω → E} (μ : Measure E)
  [Measure.IsAddHaarMeasure μ]

def LocalTrap (μ : Measure E) (F : E → E) (z : E) : Prop :=
  ∃ U ∈ 𝓝 z, μ (trapped F U) = 0

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem avoid_local_countable {ι : Type*} [Countable ι] (G : ι → E → E)
    (hX : ∀ n, AEMeasurable (X n) ν)
    (hac : ∀ n, ν.map (X n) ≪ μ) :
    ν {ω | ∃ i, follows X (G i) ω ∧ ∃ z, LocalTrap μ (G i) z ∧
      Tendsto (fun n => X n ω) atTop (𝓝 z)} = 0 := by
  letI := FiniteDimensional.proper ℝ E
  rw [Set.setOf_exists]
  apply measure_iUnion_null_iff.mpr
  intro i
  let S := {z | LocalTrap μ (G i) z}
  have localTrap (z : S) : ∃ U ∈ 𝓝 z.val, μ (trapped (G i) U) = 0 := z.property
  choose U hu ht using localTrap
  obtain ⟨t,hct,hcover⟩ := (HereditarilyLindelof_LindelofSets S).elim_countable_subcover
    (fun z : S => interior (U z)) (fun _ => isOpen_interior)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_interior_iff_mem_nhds.mpr (hu ⟨z,hz⟩)⟩)
  have hn : ν (⋃ a ∈ t, ⋃ n : ℕ, (X n) ⁻¹' trapped (G i) (U a)) = 0 := by
    apply (measure_biUnion_null_iff hct).mpr
    intro a _
    apply measure_iUnion_null_iff.mpr
    intro n
    exact nonpos_iff_eq_zero.mp ((Measure.le_map_apply (hX n) _).trans_eq (hac n (ht a)))
  refine measure_mono_null ?_ hn
  rintro ω ⟨hf,z,hz,hlim⟩
  obtain ⟨a,hat,ha⟩ := mem_iUnion₂.mp (hcover hz)
  have he : ∀ᶠ n in atTop, X n ω ∈ U a := hlim (mem_interior_iff_mem_nhds.mp ha)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and hf)
  refine mem_iUnion₂.mpr ⟨a,hat,mem_iUnion.mpr ⟨N,?_⟩⟩
  have hstep (k : ℕ) : (G i)^[k] (X N ω) = X (N+k) ω := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact (hN (N+k) (Nat.le_add_right _ _)).2.symm
  intro k
  rw [hstep]
  exact (hN (N+k) (Nat.le_add_right _ _)).1

end MAIS.Cone

namespace MAIS.CoinLine.Parity
open Mixed Chamber Finset
attribute [local instance] netHaar
attribute [local irreducible] live

def twoFlat (η : ℝ) (M : Finset Site × Finset Site) (z : MAIS.CoinLine.Flat 1) : MAIS.CoinLine.Flat 1 :=
  Frozen.flat η M.2 (Frozen.flat η M.1 z)

def parityVol : Measure (MAIS.CoinLine.Flat 1) := (volume : Measure State).map (coords 1)

theorem no_two_periodic_of_trap (η : ℝ) :
    ∀ᵐ S : State ∂volume, ∀ W : State,
    Tendsto (fun n => Z η n S) atTop (𝓝 W) →
    ¬ ∃ M : Finset Site × Finset Site,
      (∀ᶠ n in atTop, live L (u (Z η (2*n) S)) = M.1 ∧
        live L (u (Z η (2*n+1) S)) = M.2) ∧
      Cone.LocalTrap parityVol (twoFlat η M) (coords 1 W) := by
  let X (n : ℕ) (S : State) := coords 1 (Z η (2*n) S)
  have hx (n : ℕ) : AEMeasurable (X n) volume :=
    ((coords 1).continuous.measurable.comp (evolve_m 1 L eps η (2*n))).aemeasurable
  have hac (n : ℕ) : volume.map (X n) ≪ parityVol := by
    have h := (coords 1).toHomeomorph.measurableEmbedding.absolutelyContinuous_map
      (mixed_ac L eps η (Measure.AbsolutelyContinuous.refl (volume : Measure State)) (2*n))
    rw [Measure.map_map (coords 1).toHomeomorph.measurable (evolve_m 1 L eps η (2*n))] at h
    exact h
  haveI : parityVol.IsAddHaarMeasure := (coords 1).isAddHaarMeasure_map _
  have h0 := Cone.avoid_local_countable parityVol (twoFlat η) hx hac
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with S hs
  rintro W ht ⟨M,hm,htrap⟩
  apply hs
  refine ⟨M,?_,coords 1 W,htrap,?_⟩
  · unfold Cone.follows
    filter_upwards [hm] with n hn
    simp only [X,twoFlat,Frozen.flat,ContinuousLinearEquiv.symm_apply_apply]
    rw [show 2*(n+1) = 2*n+1+1 by omega,zstep,
      frozen_step η (Z η (2*n+1) S) M.2 hn.2,zstep,
      frozen_step η (Z η (2*n) S) M.1 hn.1]
  · have hh : Tendsto (fun n : ℕ => 2*n) atTop atTop := by simpa using parity_time 0
    exact ((coords 1).continuous.tendsto W).comp (ht.comp hh)

end MAIS.CoinLine.Parity

#print axioms MAIS.Cone.avoid_local_countable
#print axioms MAIS.CoinLine.Parity.no_two_periodic_of_trap

namespace MAIS.Cone

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ (U × V)] [MeasurableSpace (U × V)]
  [BorelSpace (U × V)] (μ : Measure (U × V)) [Measure.IsAddHaarMeasure μ]

/-- The lower block may contain nonreal eigenvalues or Jordan blocks;
    only its norm and the upper block conorm are used. -/
theorem block_trap_null {F : U × V → U × V} {A : U × V →L[ℝ] U × V}
    {z : U × V} (hf : HasStrictFDerivAt F A z)
    {lower upper : ℝ} (hg : max 1 lower < upper) (hnlo : 0 ≤ lower)
    (hlo : ∀ x : U × V, ‖(A x).1‖ ≤ lower * ‖x.1‖)
    (hhi : ∀ x : U × V, upper * ‖x.2‖ ≤ ‖(A x).2‖)
    (v : V) (hv : v ≠ 0) :
    LocalTrap μ F z := by
  let ε := (upper - max 1 lower)/3
  have he : 0 < ε := by dsimp [ε]; linarith
  have hg1 : 1 < upper-ε := by
    dsimp [ε]
    linarith [le_max_left (1:ℝ) lower]
  have hg2 : lower+ε < upper-ε := by
    dsimp [ε]
    linarith [le_max_right (1:ℝ) lower]
  obtain ⟨W,hW,hw⟩ := hf.approximates_deriv_on_nhds (c := ⟨ε,he.le⟩) (Or.inr he)
  let N := W ∩ closedBall z 1
  let R : Set (U × V) := {x | ‖x.2‖ ≤ ‖x.1‖}
  have hN : N ∈ 𝓝 z := inter_mem hW (closedBall_mem_nhds _ zero_lt_one)
  have hR : IsClosed R := isClosed_le continuous_snd.norm continuous_fst.norm
  have step (a b : U × V) (ha : a ∈ N) (hb : b ∈ N)
      (hc : ‖(a-b).1‖ ≤ ‖(a-b).2‖) :
      ‖(F a-F b).1‖ ≤ ‖(F a-F b).2‖ ∧
      (upper-ε)*‖(a-b).2‖ ≤ ‖(F a-F b).2‖ := by
    have h := hw a ha.1 b hb.1
    change ‖F a-F b-A (a-b)‖ ≤ ε * ‖a-b‖ at h
    have hr : ‖a-b‖ = ‖(a-b).2‖ := by rw [Prod.norm_def,max_eq_right hc]
    rw [hr] at h
    have h1 := ((le_max_left _ _).trans (by simpa only [Prod.norm_def] using h) :
      ‖(F a-F b-A (a-b)).1‖ ≤ ε * ‖(a-b).2‖)
    have h2 := ((le_max_right _ _).trans (by simpa only [Prod.norm_def] using h) :
      ‖(F a-F b-A (a-b)).2‖ ≤ ε * ‖(a-b).2‖)
    have hslow := (norm_sub_norm_le (F a - F b).1 (A (a-b)).1).trans h1
    have hfast := (norm_sub_norm_le (A (a-b)).2 (F a-F b).2).trans
      ((norm_sub_rev _ _).le.trans h2)
    have hfast' : (upper-ε)*‖(a-b).2‖ ≤ ‖(F a-F b).2‖ := by
      linarith only [hfast,hhi (a-b)]
    have hlo' : lower*‖(a-b).1‖ ≤ lower*‖(a-b).2‖ := by
      exact mul_le_mul_of_nonneg_left hc hnlo
    refine ⟨?_,hfast'⟩
    linarith only [hslow,hlo (a-b),hlo',hfast',
      mul_le_mul_of_nonneg_right hg2.le (norm_nonneg (a-b).2)]
  refine ⟨N,hN,null_of_closed_forbidden μ (S := trapped F N)
    (fun a ha => (ha 0).2) hR (fun a ha b hb => ?_) (0,v) ?_⟩
  · change ‖(a-b).2‖ ≤ ‖(a-b).1‖
    by_contra! h
    let D (n : ℕ) := F^[n] a - F^[n] b
    have hpos : 0 < ‖(D 0).2‖ := lt_of_le_of_lt (norm_nonneg _) h
    have hgrow (n : ℕ) : ‖(D n).1‖ ≤ ‖(D n).2‖ ∧
        (upper-ε)^n * ‖(D 0).2‖ ≤ ‖(D n).2‖ := by
      induction n with
      | zero => exact ⟨h.le, by simp⟩
      | succ n ih =>
        have hs := step _ _ (ha n) (hb n) ih.1
        constructor
        · simpa only [D, Function.iterate_succ_apply'] using hs.1
        · rw [pow_succ',mul_assoc]
          exact (mul_le_mul_of_nonneg_left ih.2 (by linarith only [hg1])).trans
            (by simpa only [D,Function.iterate_succ_apply'] using hs.2)
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2 / ‖(D 0).2‖) hg1
    have hbd : ‖(D n).2‖ ≤ 2 := by
      have h1 : dist (F^[n] a) z ≤ 1 := (ha n).2
      have h2 : dist (F^[n] b) z ≤ 1 := (hb n).2
      exact (le_max_right _ _).trans (by
        rw [← Prod.norm_def,← dist_eq_norm]
        linarith only [h1,h2,dist_triangle_right (F^[n] a) (F^[n] b) z])
    exact ((div_lt_iff₀ hpos).mp hn).not_ge ((hgrow n).2.trans hbd)
  · intro b hb
    change ¬ ‖b • v‖ ≤ ‖b • (0:U)‖
    simp only [norm_smul,smul_zero,norm_zero,not_le,Real.norm_eq_abs]
    exact mul_pos (abs_pos.mpr hb) (norm_pos_iff.mpr hv)

end MAIS.Cone

namespace MAIS.CoinLine.Parity

private theorem positive_zero_cubic (a b c : ℝ) (hc : 0 < c) :
    ∃ x : ℝ, 0 < x ∧ -x^3 + a*x^2 + b*x + c = 0 := by
  let R := |a| + |b| + c + 1
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg a,abs_nonneg b]
  have hs : R ≤ R^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ R-1) (by linarith : 0 ≤ R)]
  have hs1 : 1 ≤ R^2 := hR.trans hs
  have hRa : a*R^2 ≤ |a| * R^2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  have hRb : b*R ≤ |b| * R^2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
  have hRc : c ≤ c*R^2 := by nlinarith [mul_le_mul_of_nonneg_left hs1 hc.le]
  have hm : (|a|+|b|+c)*R^2 = R^3-R^2 := by
    dsimp [R]
    ring
  let f := fun x : ℝ => -x^3+a*x^2+b*x+c
  have hf0 : f 0 = c := by simp [f]
  have hfR : f R < 0 := by
    dsimp [f]
    nlinarith only [hRa,hRb,hRc, hm,hs1]
  have hR0 : 0 ≤ R := by linarith
  have hfc : Continuous f := by unfold f; fun_prop
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' hR0 hfc.continuousOn
    (show (0:ℝ) ∈ Icc (f R) (f 0) from ⟨hfR.le, by rw [hf0]; exact hc.le⟩)
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,hz⟩
  intro he
  rw [←he,hf0] at hz
  exact hc.ne' hz

open Matrix

def alternatingJac3 (q x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q^2+x*y, y-q*x, z; x-q*y, 1+x*y, 0; -q*z, x*z, 1]

/-- The explicit real expanding root on the readout/independent-gradient
    three-plane.  Spectral coordinates and null transfer are separate. -/
theorem alternatingJac3_root (q x y z : ℝ) (hx : x ≠ 0) (hz : z ≠ 0) :
    ∃ t : ℝ, 1 < t ∧ (alternatingJac3 q x y z - t • 1).det = 0 := by
  let d := q^2+x*y-1
  obtain ⟨r,hr,he⟩ := positive_zero_cubic (d+x*y)
    (-d*x*y+(y-q*x)*(x-q*y)-q*z^2) (x^2*z^2)
    (mul_pos (sq_pos_of_ne_zero hx) (sq_pos_of_ne_zero hz))
  refine ⟨1+r, by linarith,?_⟩
  rw [Matrix.det_fin_three]
  simp [alternatingJac3]
  rw [← he]
  dsimp [d]
  ring

#print axioms alternatingJac3_root

end MAIS.CoinLine.Parity

namespace MAIS.CoinLine.Parity

/-- Divisibility extracted from the exact top/non-top weight identity. -/
theorem weighted_top_mod (all top : ℤ)
    (h : 308947*all + 762055129*top = 0) : (1361:ℤ) ∣ top := by
  refine ⟨-96021*all-236847406*top,?_⟩
  linear_combination 423*h

/-- Bare arithmetic for the two projections of a putatively parallel
    gradient.  The geometric input needed at height 827 is that
    the consecutive top p-offsets sum to signed N*(N+1)/2. -/
theorem unique_tie_mod_exclude {N c : ℕ} (hN : 0 < N) (hn : N ≤ 827)
    (hc : c ≤ 827)
    (hcproj : 1361 ∣ N*(827-c))
    (hpproj : c = 827 → 1361 ∣ N*(N+1)) : False := by
  have prime : Nat.Prime 1361 := by norm_num
  have hNnot : ¬ 1361 ∣ N := fun h => by
    have hh := Nat.le_of_dvd hN h
    omega
  have htc : c = 827 := by
    have hdiv := (prime.dvd_mul.mp hcproj).resolve_left hNnot
    by_contra hne
    have hp : 0 < 827-c := by omega
    have hh := Nat.le_of_dvd hp hdiv
    omega
  have hnp := (prime.dvd_mul.mp (hpproj htc)).resolve_left hNnot
  have hh := Nat.le_of_dvd (Nat.succ_pos N) hnp
  omega

#print axioms weighted_top_mod
#print axioms unique_tie_mod_exclude
end MAIS.CoinLine.Parity

namespace MAIS.CoinLine.Parity
open Mixed Finset Matrix
attribute [local irreducible] live

theorem alternatingJac3_mul (q x y z : ℝ) :
    (!![-q, y, z; y, 1, 0; z, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) *
      !![-q, x, 0; x, 1, 0; 0, 0, 1] =
      alternatingJac3 q x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, alternatingJac3] <;> ring

theorem unique_tie_two_masks {Y : ℕ → State} {U : Hidden} {i : Site}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (hi : g U i = 0) (huq : ∀ j, j ≠ i → g U j ≠ 0) :
    ∀ᶠ n in atTop, live L (u (Y n)) = live L U ∨
      live L (u (Y n)) = insert i (live L U) := by
  classical
  have hh : ∀ᶠ n in atTop, ∀ j : Site, j ≠ i →
      (0 < g (u (Y n)) j ↔ 0 < g U j) := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => (h hj).elim
    · rcases lt_or_gt_of_ne (huq j hj) with hn|hp
      · exact ((g_limit hu j).eventually (gt_mem_nhds hn)).mono fun n hn' _ =>
          iff_of_false hn'.not_gt hn.not_gt
      · exact ((g_limit hu j).eventually (lt_mem_nhds hp)).mono fun n hp' _ =>
          iff_of_true hp' hp
  filter_upwards [hh] with n hn
  by_cases hn' : 0 < g (u (Y n)) i
  · right
    ext j
    by_cases hj : j = i
    · subst j
      simp [mem_live,hn']
    · simp [Finset.mem_insert, hj, mem_live, hn j hj]
  · left
    ext j
    by_cases hj : j = i
    · subst j
      simp [mem_live,hi,hn']
    · rw [mem_live, mem_live, hn j hj]

#print axioms alternatingJac3_mul
#print axioms unique_tie_two_masks
end MAIS.CoinLine.Parity

namespace MAIS.Cone

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- A local trap in any adapted continuous linear chart transfers to the
    original state measure; no image-measurability of the trap is needed. -/
theorem localTrap_pull (μ : Measure E) (C : E ≃L[ℝ] F)
    (g : E → E) (z : E)
    (h : LocalTrap (μ.map C) (fun y : F => C (g (C.symm y))) (C z)) :
    LocalTrap μ g z := by
  let f := fun y : F => C (g (C.symm y))
  obtain ⟨U,hu,hn⟩ := h
  have hh (n : ℕ) (x : E) : f^[n] (C x) = C (g^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
                   simp [f]
  refine ⟨C ⁻¹' U,C.continuous.continuousAt hu,?_⟩
  have he : trapped g (C ⁻¹' U) = C ⁻¹' trapped f U := by
    ext x
    simp only [trapped,mem_setOf_eq,mem_preimage,hh]
  rw [he]
  exact nonpos_iff_eq_zero.mp ((Measure.le_map_apply
    C.continuous.measurable.aemeasurable _).trans_eq hn)

#print axioms localTrap_pull
end MAIS.Cone

#print axioms MAIS.Cone.block_trap_null

namespace MAIS.CoinLine.Parity
open Mixed Finset
attribute [local irreducible] live

theorem admits_live (U : Hidden) : Frozen.Admits (live L U) U := by
  intro j
  by_cases h : 0 < g U j
  · rw [if_pos (mem_live.mpr h),max_eq_left h.le]
  · rw [if_neg (fun hm => h (mem_live.mp hm)),max_eq_right (le_of_not_gt h)]

theorem admits_insert_tie {U : Hidden} {i : Site} (hi : g U i = 0) :
    Frozen.Admits (insert i (live L U)) U := by
  intro j
  by_cases hj : j = i
  · subst j
    simp [hi]
  · simpa only [Finset.mem_insert,hj,false_or] using admits_live U j

#print axioms admits_insert_tie

end MAIS.CoinLine.Parity

namespace MAIS.CoinLine.Parity.Frozen
open Mixed Chamber Finset

theorem admits_fixed {η : ℝ} {M : Finset Site} {S : State}
    (h0 : a S = 0) (hm : Admits M (u S)) (hb : balanced (u S)) :
    F η M S = S := by
  have hz (i : Site) : Chamber.margin x label (K M) i S = 0 := by
    simp only [Chamber.margin,Fin.sum_univ_one,show (S 0).1=0 from h0,zero_mul,ite_self,mul_zero]
  have hsum : (∑ i ∈ M, weight eps i * label i * g (u S) i) = 0 := by
    calc
      _ = ∑ i : Site, if i ∈ M then weight eps i * label i * g (u S) i else 0 := by
        rw [Finset.sum_ite_mem,Finset.univ_inter]
      _ = _ := by
        unfold balanced at hb
        rw [← hb]
        apply sum_congr rfl
        intro i _
        rw [← hm i]
        split <;> simp_all
  have hsum' : (∑ i ∈ M, weight eps i * (1 / (1 + 1)) * label i * g (u S) i) = 0 := by
    calc
      _ = (1 / (1 + 1)) * (∑ i ∈ M, weight eps i * label i * g (u S) i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = 0 := by rw [hsum,mul_zero]
  funext j
  rw [Subsingleton.elim j (0:Fin 1)]
  change (extension x label (weight eps) η (K M) S) 0 = S 0
  rw [extension_formula]
  simp [Prod.ext_iff,hz,Smooth.residual,show (S 0).1=0 from h0, K,
    show ∑ i ∈ M, weight eps i * (1+1)⁻¹ * label i * gate (S 0).2 (x i) = 0 by
      simpa [one_div,g,u] using hsum']

end MAIS.CoinLine.Parity.Frozen

namespace MAIS.CoinLine.Parity
open Mixed Chamber Finset
theorem twoFlat_deriv {η : ℝ} {S : State} {M : Finset Site × Finset Site}
    (hfix : Frozen.F η M.1 S = S) :
    HasStrictFDerivAt (twoFlat η M)
      ((coords 1).toContinuousLinearMap.comp
        ((Frozen.D η M.2 S).comp ((Frozen.D η M.1 S).comp
          (coords 1).symm.toContinuousLinearMap))) (coords 1 S) := by
  have hd0 : HasStrictFDerivAt (Frozen.F η M.1) (Frozen.D η M.1 S) S :=
    (Smooth.batch_analytic (margin_analytic x label (Frozen.K M.1))
      (Chamber.action x label (weight eps) η (Frozen.K M.1)) S
      (Set.mem_univ _)).hasStrictFDerivAt
  have hd1 : HasStrictFDerivAt (Frozen.F η M.2) (Frozen.D η M.2 S)
      (Frozen.F η M.1 S) := by
    rw [hfix]
    exact (Smooth.batch_analytic (margin_analytic x label (Frozen.K M.2))
      (Chamber.action x label (weight eps) η (Frozen.K M.2)) S
      (Set.mem_univ _)).hasStrictFDerivAt
  have hi : HasStrictFDerivAt (Frozen.F η M.1) (Frozen.D η M.1 S)
      ((coords 1).symm (coords 1 S)) := by simpa using hd0
  have h01 := hi.comp (coords 1 S) ((coords 1).symm.toContinuousLinearMap.hasStrictFDerivAt)
  have hd1' : HasStrictFDerivAt (Frozen.F η M.2) (Frozen.D η M.2 S)
      ((Frozen.F η M.1 ∘ (coords 1).symm) (coords 1 S)) := by simpa using hd1
  have h2 := hd1'.comp (coords 1 S) h01
  have h3 := (coords 1).toContinuousLinearMap.hasStrictFDerivAt.comp (coords 1 S) h2
  have he : ((coords 1).toContinuousLinearMap ∘
      (Frozen.F η M.2 ∘ (Frozen.F η M.1 ∘ (coords 1).symm))) = twoFlat η M := by
    funext z
    simp only [Function.comp_apply,twoFlat,Frozen.flat,
      ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
  rw [←he]
  exact h3

#print axioms Frozen.admits_fixed
#print axioms twoFlat_deriv
end MAIS.CoinLine.Parity

namespace MAIS.CoinLine.Parity
open Mixed MeasureTheory
attribute [local instance] netHaar

theorem clean_training_readouts (η : ℝ) :
    ∀ᵐ S : State ∂volume, ∀ n : ℕ, ∀ i : Site, g (u (Z η n S)) i ≠ 0 := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro i
  have hx := mixed_ac L eps η (m:=1) (Measure.AbsolutelyContinuous.refl volume) n
  have hm := ae_of_ae_map (μ:=volume) (evolve_m 1 L eps η n).aemeasurable
    ((ae_clean 1 (Mixed.x i)).filter_mono hx.ae_le)
  exact hm.mono fun S h => (h.1 0).2.2.2.2

#print axioms clean_training_readouts
end MAIS.CoinLine.Parity

