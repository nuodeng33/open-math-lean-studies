import MAISO51Global
import MAISO51Moments
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Sequences

/-!
# O51: completeness of the stationary candidate rule

The smooth chart lemmas treat a point on a closed clipping chamber by extending
the value and full derivative from its open part. The moment identities and
the open chart hypotheses are used separately from the algebra of the ray scale.
-/

open Filter Set
open scoped Topology

namespace MAIS.O51Candidates

noncomputable section

open O51Global

def profiledGain {X : Type*} (M D r : X → ℝ) (penalty : ℝ) (x : X) : ℝ :=
  (M x) ^ 2 / (D x + penalty * r x)

/-- The scale in the square-completion identity yields the profiled energy. -/
theorem rayEnergy_at_profiledScale {X : Type*} {M D r : X → ℝ} {penalty C : ℝ} {x : X}
    (hA : 0 < D x + penalty * r x) :
    rayEnergy C (M x) (D x) (r x) penalty (M x / (D x + penalty * r x)) =
      C - profiledGain M D r penalty x := by
  rw [rayEnergy_completeSquare C _ _ _ penalty _ hA.ne', sub_self]
  simp [profiledGain]

/-- The positive denominator in the paper's profiled gain chart, using the
normalized output moment at the corresponding open ray. -/
theorem gain_branch_denominator_pos {Q D penalty t : ℝ}
    (ht : 0 < t) (hA : 0 < D + penalty * (2 * t ^ 2)) (hQ : Q = 24 * t * D) :
    0 < 24 * t * (Q + 48 * penalty * t ^ 3) := by
  rw [hQ, show 24 * t * D + 48 * penalty * t ^ 3 =
    24 * t * (D + penalty * (2 * t ^ 2)) by ring]
  exact mul_pos (mul_pos (by norm_num) ht) (mul_pos (mul_pos (by norm_num) ht) hA)

/-- Equations (5)–(6) and (14) give the agreement hypotheses of the
stationary-selection lemmas as soon as the two guarded moment identities hold. -/
theorem paper_branch_agreement {X : Type*} {V : Set X}
    {t M D P Q : X → ℝ} {K penalty : ℝ} (hK : 0 < K)
    (ht : ∀ x ∈ V, 0 < t x) (hA : ∀ x ∈ V, 0 < D x + penalty * (2 * (t x) ^ 2))
    (hP : ∀ x ∈ V, P x = 24 * t x * M x) (hQ : ∀ x ∈ V, Q x = 24 * t x * D x) :
    EqOn (fun x => (P x) ^ 2)
      (fun x => profiledGain M D (fun y => 2 * (t y) ^ 2) penalty x *
        (24 * t x * (Q x + 48 * penalty * (t x) ^ 3))) V ∧
    EqOn (fun x => (P x) ^ 2 - 24 * K * t x * Q x)
      (fun x => rayCutoff K (M x) (D x) (2 * (t x) ^ 2) *
        (1152 * K * (t x) ^ 4)) V := by
  constructor <;> intro x hx
  · have hden := gain_branch_denominator_pos (ht x hx) (hA x hx) (hQ x hx)
    apply (div_eq_iff hden.ne').mp
    dsimp only
    rw [hP x hx, hQ x hx]
    exact (rational_selector_identities (M x) (D x) K (t x) penalty hK (ht x hx)).1
  · have htx := ht x hx
    have hden : 0 < 1152 * K * (t x) ^ 4 := by positivity
    apply (div_eq_iff hden.ne').mp
    dsimp only
    rw [hP x hx, hQ x hx]
    exact (rational_selector_identities (M x) (D x) K (t x) penalty hK (ht x hx)).2

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point satisfying nonstrict affine clipping guards is in the closure of the
strict chamber whenever that chamber has a strict witness. The affine condition
is needed only along the segment from the point to the witness. -/
theorem clippingChamber_mem_closure {ι : Type*} {A : ι → E → ℝ} {x w : E}
    (hweak : ∀ i, 0 ≤ A i x) (hstrict : ∀ i, 0 < A i w)
    (haffine : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i,
      A i ((1 - a) • x + a • w) = (1 - a) * A i x + a * A i w) :
    x ∈ closure {y | ∀ i, 0 < A i y} := by
  let p : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hp : Tendsto p atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcont : Continuous (fun a : ℝ => (1 - a) • x + a • w) := by fun_prop
  have hlim : Tendsto (fun n => (1 - p n) • x + p n • w) atTop (𝓝 x) := by
    simpa using (hcont.continuousAt (x := 0)).tendsto.comp hp
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n i => ?_)
  have hpn : 0 < p n := pow_pos (by norm_num) _
  have hpn' : p n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [haffine (p n) ⟨hpn.le, hpn'⟩ i]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hpn') (hweak i))
    (mul_pos hpn (hstrict i))

/-- The strict guards of a finite clipping chamber give an open set. -/
theorem clippingChamber_isOpen {X ι : Type*} [TopologicalSpace X] [Finite ι] {A : ι → X → ℝ}
    (hA : ∀ i, Continuous (A i)) : IsOpen {y | ∀ i, 0 < A i y} := by
  rw [show {y | ∀ i, 0 < A i y} = ⋂ i, (A i) ⁻¹' Ioi 0 by ext; simp]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (hA i)

private theorem eq_at_chamber_closure {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    [T2Space F] {f g : X → F} {V : Set X} {x : X} (hx : x ∈ closure V)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (heq : EqOn f g V) :
    f x = g x := by
  haveI : NeBot (𝓝[V] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have h : f =ᶠ[𝓝[V] x] g := Filter.mem_of_superset self_mem_nhdsWithin heq
  exact tendsto_nhds_unique_of_eventuallyEq hf.continuousWithinAt hg.continuousWithinAt
    h

/-- Equality of two C¹ chart expressions on an open chamber transports both the
value and the ambient Fréchet derivative to points in its closure. -/
theorem value_and_fderiv_eq_on_chamberClosure {U V : Set E} {f g : E → ℝ} {x : E}
    (hU : IsOpen U) (hV : IsOpen V) (hxU : x ∈ U) (hxV : x ∈ closure V)
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U) (heq : EqOn f g V) :
    f x = g x ∧ fderiv ℝ f x = fderiv ℝ g x := by
  have hn := hU.mem_nhds hxU
  constructor
  · exact eq_at_chamber_closure hxV (hf.continuousOn x hxU |>.continuousAt hn)
      (hg.continuousOn x hxU |>.continuousAt hn) heq
  · apply eq_at_chamber_closure hxV
      (hf.continuousOn_fderiv_of_isOpen hU le_rfl x hxU |>.continuousAt hn)
      (hg.continuousOn_fderiv_of_isOpen hU le_rfl x hxU |>.continuousAt hn)
    intro y hy
    have h : f =ᶠ[𝓝 y] g := Filter.mem_of_superset (hV.mem_nhds hy) heq
    exact h.fderiv_eq

/-- Equation (7) in ambient form. Applying the derivative equality to the
three coordinate vectors gives the three partial-derivative equations. -/
def StationaryRatio (N D : E → ℝ) (x : E) (z : ℝ) : Prop :=
  0 < D x ∧ N x = z * D x ∧ fderiv ℝ N x = z • fderiv ℝ D x

theorem StationaryRatio.directionalEquation {N D : E → ℝ} {x v : E} {z : ℝ}
    (h : StationaryRatio N D x z) :
    fderiv ℝ N x v - z * fderiv ℝ D x v = 0 := by
  rw [h.2.2]
  simp [smul_eq_mul]

/-- A local maximum of the physical profiled gain satisfies all stationary
polynomial equations in any incident chamber whose interior has it as a
limit. The maximum and the derivatives are ambient. -/
theorem stationaryRatio_of_localMax_on_chamberClosure
    {U V : Set E} {F N D : E → ℝ} {x : E}
    (hU : IsOpen U) (hV : IsOpen V) (hxU : x ∈ U) (hxV : x ∈ closure V)
    (hF : ContDiffOn ℝ 1 F U) (hN : ContDiffOn ℝ 1 N U) (hD : ContDiffOn ℝ 1 D U)
    (hbranch : EqOn N (F * D) V) (hden : 0 < D x) (hmax : IsLocalMax F x) :
    StationaryRatio N D x (F x) := by
  obtain ⟨hvalue, hderiv⟩ :=
    value_and_fderiv_eq_on_chamberClosure hU hV hxU hxV hN (hF.mul hD) hbranch
  refine ⟨hden, hvalue, ?_⟩
  have hn := hU.mem_nhds hxU
  have hdf := (hF.contDiffAt hn).differentiableAt le_rfl
  have hdd := (hD.contDiffAt hn).differentiableAt le_rfl
  rw [hderiv, (hdf.hasFDerivAt.fun_mul hdd.hasFDerivAt).fderiv, hmax.fderiv_eq_zero]
  simp

/-- A guarded stationary root gives the actual gain on its ray. This uses just
value agreement and the denominator guard, even at a zero clipping level. -/
theorem stationaryRatio_value {U V : Set E} {F N D : E → ℝ} {x : E} {z : ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hxV : x ∈ closure V)
    (hF : ContinuousOn F U) (hN : ContinuousOn N U) (hD : ContinuousOn D U)
    (hbranch : EqOn N (F * D) V) (hz : StationaryRatio N D x z) : z = F x := by
  have hn := hU.mem_nhds hxU
  have hvalue := eq_at_chamber_closure hxV (hN x hxU |>.continuousAt hn)
    ((hF.mul hD) x hxU |>.continuousAt hn) hbranch
  exact mul_right_cancel₀ hz.1.ne' (hz.2.1.symm.trans hvalue)

/-- The pure gain and the guarded stationary values of the chamber quotients. -/
def candidateGains {ι : Type*} (U : Set E) (V : ι → Set E)
    (N D : ι → E → ℝ) (K : ℝ) : Set ℝ :=
  insert K {z | ∃ i x, x ∈ U ∧ x ∈ closure (V i) ∧ StationaryRatio (N i) (D i) x z}

/-- The guarded root values cannot overstate a bound on the physical gain. -/
theorem candidateGains_upper_bound {ι : Type*} {U : Set E} {V : ι → Set E}
    {F : E → ℝ} {N D : ι → E → ℝ} {K Z : ℝ}
    (hU : IsOpen U) (hF : ContinuousOn F U)
    (hN : ∀ i, ContinuousOn (N i) U) (hD : ∀ i, ContinuousOn (D i) U)
    (hbranch : ∀ i, EqOn (N i) (F * D i) (V i))
    (hpure : K ≤ Z) (hbound : ∀ x ∈ U, F x ≤ Z) :
    ∀ z ∈ candidateGains U V N D K, z ≤ Z := by
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | ⟨i, x, hxU, hxV, hx⟩
  · exact hpure
  · rw [stationaryRatio_value hU hxU hxV hF (hN i) (hD i) (hbranch i) hx]
    exact hbound x hxU

/-- A physical chart maximizer at least as good as pure is included among the
stationary values and gives the greatest candidate value. -/
theorem isGreatest_candidateGains_of_chart_max {ι : Type*} {U : Set E} {V : ι → Set E}
    {F : E → ℝ} {N D : ι → E → ℝ} {K : ℝ} {x : E} {i : ι}
    (hU : IsOpen U) (hV : IsOpen (V i)) (hxU : x ∈ U) (hxV : x ∈ closure (V i))
    (hF : ContDiffOn ℝ 1 F U) (hN : ∀ j, ContDiffOn ℝ 1 (N j) U)
    (hD : ∀ j, ContDiffOn ℝ 1 (D j) U)
    (hbranch : ∀ j, EqOn (N j) (F * D j) (V j)) (hden : 0 < D i x)
    (hpure : K ≤ F x) (hmax : ∀ y ∈ U, F y ≤ F x) :
    IsGreatest (candidateGains U V N D K) (F x) := by
  have hl : IsLocalMax F x :=
    Filter.mem_of_superset (hU.mem_nhds hxU) (fun y hy => hmax y hy)
  refine ⟨Set.mem_insert_of_mem _ ⟨i, x, hxU, hxV, ?_⟩, ?_⟩
  · exact stationaryRatio_of_localMax_on_chamberClosure
      hU hV hxU hxV hF (hN i) (hD i) (hbranch i) hden hl
  · exact candidateGains_upper_bound hU hF.continuousOn (fun j => (hN j).continuousOn)
      (fun j => (hD j).continuousOn) hbranch hpure hmax

/-- Complement to completing the square: a competitive positive scale actually
has a positive cross moment. -/
theorem crossMoment_pos_of_competitive_scale {C K M D r penalty s : ℝ}
    (hK : 0 < K) (hs : 0 < s) (hA : 0 < D + penalty * r)
    (hcomp : rayEnergy C M D r penalty s ≤ C - K) : 0 < M := by
  by_contra! hm
  unfold rayEnergy at hcomp
  have hsM : s * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le hm
  have hsD : 0 ≤ s ^ 2 * (D + penalty * r) := mul_nonneg (sq_nonneg _) hA.le
  linarith

/-- The feasible minimum over strictly positive scales is attained when the
cross moment is positive. Any minimizing positive scale is the profiled one. -/
theorem positive_scale_min_iff {C M D r penalty s : ℝ}
    (hM : 0 < M) (hA : 0 < D + penalty * r) :
    (∀ t > 0, rayEnergy C M D r penalty s ≤ rayEnergy C M D r penalty t) ↔
      s = M / (D + penalty * r) := by
  constructor
  · intro h
    specialize h _ (div_pos hM hA)
    rw [rayEnergy_completeSquare C M D r penalty s hA.ne',
      rayEnergy_completeSquare C M D r penalty _ hA.ne', sub_self, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero] at h
    by_contra hne
    have hpos := mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith
  · intro h t _
    exact (rayEnergy_min_iff C M D r penalty s hA).2 h t

/-- Global minimization over physical (positive-scale) chart points implies
ambient stationarity of the gain. The same comparison proves dominance over
every ray in the open admissible set and over the pure gain. -/
theorem profiled_ray_global_stationary
    {U V : Set E} {M D r N B : E → ℝ} {C K penalty s : ℝ} {x : E}
    (hU : IsOpen U) (hV : IsOpen V) (hxU : x ∈ U) (hxV : x ∈ closure V)
    (hN : ContDiffOn ℝ 1 N U) (hB : ContDiffOn ℝ 1 B U)
    (hMdiff : ContDiffOn ℝ 1 M U) (hDdiff : ContDiffOn ℝ 1 D U)
    (hrdiff : ContDiffOn ℝ 1 r U)
    (hbranch : EqOn N (profiledGain M D r penalty * B) V) (hden : 0 < B x)
    (hM : ∀ y ∈ U, 0 < M y) (hA : ∀ y ∈ U, 0 < D y + penalty * r y)
    (hmin : ∀ y ∈ U, ∀ t > 0,
      rayEnergy C (M x) (D x) (r x) penalty s ≤ rayEnergy C (M y) (D y) (r y) penalty t)
    (hpure : rayEnergy C (M x) (D x) (r x) penalty s ≤ C - K) :
    s = M x / (D x + penalty * r x) ∧
      StationaryRatio N B x (profiledGain M D r penalty x) ∧
      K ≤ profiledGain M D r penalty x ∧
      ∀ y ∈ U, profiledGain M D r penalty y ≤ profiledGain M D r penalty x := by
  have hs := (positive_scale_min_iff (hM x hxU) (hA x hxU)).mp (hmin x hxU)
  have he : rayEnergy C (M x) (D x) (r x) penalty s = C - profiledGain M D r penalty x := by
    rw [hs, rayEnergy_at_profiledScale (hA x hxU)]
  have hmax : ∀ y ∈ U, profiledGain M D r penalty y ≤ profiledGain M D r penalty x := by
    intro y hy
    have h := hmin y hy _ (div_pos (hM y hy) (hA y hy))
    rw [he, rayEnergy_at_profiledScale (hA y hy)] at h
    linarith
  have hf : ContDiffOn ℝ 1 (profiledGain M D r penalty) U := by
    exact (hMdiff.pow 2).div (hDdiff.add (contDiffOn_const.mul hrdiff))
      (fun y hy => (hA y hy).ne')
  have hloc : IsLocalMax (profiledGain M D r penalty) x :=
    Filter.mem_of_superset (hU.mem_nhds hxU) (fun y hy => hmax y hy)
  exact ⟨hs, stationaryRatio_of_localMax_on_chamberClosure hU hV hxU hxV
    hf hN hB hbranch hden hloc, by linarith, hmax⟩

/-- At a global mixed tie, the profiled cutoff is maximized as a function of
the ray coordinates. Every incident clipping chamber contributes the
corresponding stationary cutoff equations. -/
theorem cutoff_ray_global_tie_stationary
    {U V : Set E} {M D r N B : E → ℝ} {C K penalty s : ℝ} {x : E}
    (hU : IsOpen U) (hV : IsOpen V) (hxU : x ∈ U) (hxV : x ∈ closure V)
    (hN : ContDiffOn ℝ 1 N U) (hB : ContDiffOn ℝ 1 B U)
    (hMdiff : ContDiffOn ℝ 1 M U) (hDdiff : ContDiffOn ℝ 1 D U)
    (hrdiff : ContDiffOn ℝ 1 r U)
    (hbranch : EqOn N (fun y => rayCutoff K (M y) (D y) (r y) * B y) V)
    (hden : 0 < B x) (hK : 0 < K)
    (hM : ∀ y ∈ U, 0 < M y) (hr : ∀ y ∈ U, 0 < r y)
    (hA : ∀ y ∈ U, 0 < D y + penalty * r y)
    (hopt : ∀ y ∈ U, ∀ t > 0, C - K ≤ rayEnergy C (M y) (D y) (r y) penalty t)
    (htie : rayEnergy C (M x) (D x) (r x) penalty s = C - K) :
    rayCutoff K (M x) (D x) (r x) = penalty ∧ StationaryRatio N B x penalty := by
  have hscale :
      s = M x / (D x + penalty * r x) :=
    (positive_scale_min_iff (hM x hxU) (hA x hxU)).1
      (fun t ht => htie ▸ hopt x hxU t ht)
  have hg : (M x) ^ 2 / (D x + penalty * r x) = K := by
    rw [hscale, rayEnergy_at_profiledScale (hA x hxU)] at htie
    unfold profiledGain at htie
    linarith
  have ha : (M x) ^ 2 / K = D x + penalty * r x :=
    (div_eq_iff hK.ne').2 (by
      simpa only [mul_comm] using (div_eq_iff (hA x hxU).ne').1 hg)
  have hxcut : rayCutoff K (M x) (D x) (r x) = penalty := by
    unfold rayCutoff
    rw [ha]
    exact (div_eq_iff (hr x hxU).ne').2 (by ring)
  have hmax : ∀ y ∈ U, rayCutoff K (M y) (D y) (r y) ≤ penalty := by
    intro y hy
    by_contra! h
    obtain ⟨t, ht, hval⟩ := (ray_strictly_beats_pure_iff C K (M y) (D y) (r y) penalty
      hK (hM y hy) (hr y hy) (hA y hy)).2 h
    exact hval.not_ge (hopt y hy t ht)
  let cutoff : E → ℝ := fun y => rayCutoff K (M y) (D y) (r y)
  have hf : ContDiffOn ℝ 1 cutoff U := by
    exact (((hMdiff.pow 2).div_const K).sub hDdiff).div hrdiff
      (fun y hy => (hr y hy).ne')
  have hloc : IsLocalMax cutoff x :=
    Filter.mem_of_superset (hU.mem_nhds hxU) (fun y hy => by
      change rayCutoff K (M y) (D y) (r y) ≤ rayCutoff K (M x) (D x) (r x)
      rw [hxcut]
      exact hmax y hy)
  have hstationary : StationaryRatio N B x (cutoff x) :=
    stationaryRatio_of_localMax_on_chamberClosure
      hU hV hxU hxV hf hN hB hbranch hden hloc
  exact ⟨hxcut, hxcut ▸ hstationary⟩

end Charts

section O51Clipping

/-- Corner offsets without the bias, in decreasing order. The first ordering
applies on the side where the sum of the own and cross coefficients is positive. -/
def cornerOffset {R : Type*} [Ring R] (firstOrder : Bool) (a g : R) (i : Fin 4) : R :=
  match i.val with
  | 0 => a
  | 1 => if firstOrder then a + g else 0
  | 2 => if firstOrder then 0 else a + g
  | _ => g

def nextCornerGuard {R : Type*} [Ring R] (firstOrder : Bool) (a g b : R) (j : Fin 4) : R :=
  if hj : j.val + 1 < 4 then -(b + cornerOffset firstOrder a g ⟨j.val + 1, hj⟩) else 1

/-- The eight affine guards, with coordinates in the order (t, h, k).
The flag distinguishes the sides t ≤ 1 and t ≥ 1. The two indices
are zero-based indices for the last active corner of each row. -/
def o51ClippingGuard {R : Type*} [Ring R] (large : Bool) (j l : Fin 4)
    (x : R × R × R) (i : Fin 8) : R :=
  let t := x.1
  let h := x.2.1
  let k := x.2.2
  match i.val with
  | 0 => t
  | 1 => h + 1
  | 2 => k + t
  | 3 => if large then t - 1 else 1 - t
  | 4 => h + cornerOffset (!large) 1 (-t) j
  | 5 => nextCornerGuard (!large) 1 (-t) h j
  | 6 => k + cornerOffset large t (-1) l
  | _ => nextCornerGuard large t (-1) k l

/-- Substitution commutes with the guard polynomials used by the physical
clipping test. -/
theorem map_o51ClippingGuard {R T : Type*} [Ring R] [Ring T] (f : R →+* T)
    (large : Bool) (j l : Fin 4) (x : R × R × R) (i : Fin 8) :
    f (o51ClippingGuard large j l x i) =
      o51ClippingGuard large j l (f x.1, f x.2.1, f x.2.2) i := by
  have ho (order : Bool) (a g : R) (m : Fin 4) :
      f (cornerOffset order a g m) = cornerOffset order (f a) (f g) m := by
    cases order <;> fin_cases m <;> simp [cornerOffset]
  have hn (order : Bool) (a g b : R) (m : Fin 4) :
      f (nextCornerGuard order a g b m) = nextCornerGuard order (f a) (f g) (f b) m := by
    unfold nextCornerGuard
    split_ifs <;> simp [ho]
  fin_cases i <;> cases large <;> simp [o51ClippingGuard, ho, hn]

/-- Both corner orders are weakly decreasing under their corresponding
clipping-side guard, including when their two middle corners coincide. -/
theorem cornerOffset_antitone {firstOrder : Bool} {a g : ℝ} (ha : 0 ≤ a) (hg : g ≤ 0)
    (hside : 0 ≤ if firstOrder then a + g else -(a + g)) :
    Antitone (cornerOffset firstOrder a g) := by
  intro i j hij
  cases firstOrder <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fin.le_iff_val_le_val] at hij
  all_goals simp [cornerOffset] at *
  all_goals linarith

/-- The two prefix guards imply the required signs at every active and
inactive corner, respectively. Equality at a clipped corner is allowed. -/
theorem corner_signs_of_prefix {firstOrder : Bool} {a g b : ℝ} {j : Fin 4}
    (horder : Antitone (cornerOffset firstOrder a g))
    (hactive : 0 ≤ b + cornerOffset firstOrder a g j)
    (hinactive : 0 ≤ nextCornerGuard firstOrder a g b j) :
    (∀ i ≤ j, 0 ≤ b + cornerOffset firstOrder a g i) ∧
      (∀ i > j, b + cornerOffset firstOrder a g i ≤ 0) := by
  constructor
  · intro i hi
    exact hactive.trans (add_le_add_left (horder hi) b)
  · intro i hi
    have hji : j.val + 1 ≤ i.val := Nat.succ_le_of_lt hi
    have hj : j.val + 1 < 4 := hji.trans_lt i.isLt
    have hnext : b + cornerOffset firstOrder a g ⟨j.val + 1, hj⟩ ≤ 0 := by
      rw [nextCornerGuard, dif_pos hj] at hinactive
      exact neg_nonneg.mp hinactive
    exact (add_le_add_left (horder hji) b).trans hnext

private theorem exists_corner_prefix (firstOrder : Bool) (a g b : ℝ)
    (h0 : 0 ≤ b + cornerOffset firstOrder a g 0) :
    ∃ j, 0 ≤ b + cornerOffset firstOrder a g j ∧ 0 ≤ nextCornerGuard firstOrder a g b j := by
  by_cases h1 : 0 ≤ b + cornerOffset firstOrder a g 1
  · by_cases h2 : 0 ≤ b + cornerOffset firstOrder a g 2
    · by_cases h3 : 0 ≤ b + cornerOffset firstOrder a g 3
      · exact ⟨3, h3, by norm_num [nextCornerGuard]⟩
      · refine ⟨2, h2, ?_⟩
        simpa [nextCornerGuard] using
          (neg_nonneg.mpr (le_of_not_ge h3))
    · refine ⟨1, h1, ?_⟩
      simpa [nextCornerGuard] using
        (neg_nonneg.mpr (le_of_not_ge h2))
  · refine ⟨0, h0, ?_⟩
    simpa [nextCornerGuard] using
      (neg_nonneg.mpr (le_of_not_ge h1))

private theorem covers_on_side (large : Bool) (x : ℝ × ℝ × ℝ)
    (ht : 0 ≤ x.1) (hh : 0 ≤ x.2.1 + 1) (hk : 0 ≤ x.2.2 + x.1)
    (hside : 0 ≤ if large then x.1 - 1 else 1 - x.1) :
    ∃ j l, ∀ i, 0 ≤ o51ClippingGuard large j l x i := by
  obtain ⟨j, hj, hj'⟩ :=
    exists_corner_prefix (!large) 1 (-x.1) x.2.1 (by simpa [cornerOffset] using hh)
  obtain ⟨l, hl, hl'⟩ :=
    exists_corner_prefix large x.1 (-1) x.2.2 (by simpa [cornerOffset] using hk)
  refine ⟨j, l, fun i => ?_⟩
  fin_cases i
  · exact ht
  · exact hh
  · exact hk
  · exact hside
  · exact hj
  · exact hj'
  · exact hl
  · exact hl'

/-- Every admissible opposite-sign ray belongs to at least one of the 32
closed clipping chambers. -/
theorem o51_clippingChamber_covers {x : ℝ × ℝ × ℝ}
    (ht : 0 < x.1) (hh : -1 < x.2.1) (hk : -x.1 < x.2.2) :
    ∃ large j l, ∀ i, 0 ≤ o51ClippingGuard large j l x i := by
  have hh' : 0 ≤ x.2.1 + 1 := by linarith
  have hk' : 0 ≤ x.2.2 + x.1 := by linarith
  rcases le_total x.1 1 with hsmall | hlarge
  · exact ⟨false, covers_on_side false x ht.le hh' hk' (sub_nonneg.mpr hsmall)⟩
  · exact ⟨true, covers_on_side true x ht.le hh' hk' (sub_nonneg.mpr hlarge)⟩

private def strictWitnessBias (large secondRow : Bool) (j : Fin 4) : ℝ :=
  match large, secondRow, j.val with
  | false, false, 0 => -3 / 4
  | false, false, 1 => -1 / 4
  | false, false, 2 => 1 / 4
  | false, false, _ => 1
  | false, true, 0 => -1 / 4
  | false, true, 1 => 1 / 4
  | false, true, 2 => 3 / 4
  | false, true, _ => 2
  | true, false, 0 => -1 / 2
  | true, false, 1 => 1 / 2
  | true, false, 2 => 3 / 2
  | true, false, _ => 3
  | true, true, 0 => -3 / 2
  | true, true, 1 => -1 / 2
  | true, true, 2 => 1 / 2
  | true, true, _ => 2

private def strictWitness (large : Bool) (j l : Fin 4) : ℝ × ℝ × ℝ :=
  (if large then 2 else 1 / 2, strictWitnessBias large false j, strictWitnessBias large true l)

/-- Every sign-consistent clipping chamber has a strict witness. The two
ratio values are 1/2 and 2. The biases lie in the appropriate open knot intervals. -/
theorem o51_clippingChamber_strict_witness (large : Bool) (j l : Fin 4) :
    ∃ w : ℝ × ℝ × ℝ, ∀ i, 0 < o51ClippingGuard large j l w i := by
  refine ⟨strictWitness large j l, fun i => ?_⟩
  cases large <;> fin_cases j <;> fin_cases l <;> fin_cases i <;>
    norm_num [o51ClippingGuard, strictWitness, strictWitnessBias, cornerOffset, nextCornerGuard]

private theorem o51_clippingGuard_affine (large : Bool) (j l : Fin 4) (i : Fin 8)
    (x w : ℝ × ℝ × ℝ) (a : ℝ) :
    o51ClippingGuard large j l ((1 - a) • x + a • w) i =
      (1 - a) * o51ClippingGuard large j l x i + a * o51ClippingGuard large j l w i := by
  fin_cases i
  · simp [o51ClippingGuard, smul_eq_mul]
  · simp [o51ClippingGuard, smul_eq_mul]; ring
  · simp [o51ClippingGuard, smul_eq_mul]; ring
  · cases large <;> simp [o51ClippingGuard, smul_eq_mul] <;> ring
  · cases large <;> fin_cases j <;> simp [o51ClippingGuard, cornerOffset, smul_eq_mul] <;> ring
  · cases large <;> fin_cases j <;>
      norm_num [o51ClippingGuard, nextCornerGuard, cornerOffset, smul_eq_mul] <;> ring
  · cases large <;> fin_cases l <;> simp [o51ClippingGuard, cornerOffset, smul_eq_mul] <;> ring
  · cases large <;> fin_cases l <;>
      norm_num [o51ClippingGuard, nextCornerGuard, cornerOffset, smul_eq_mul] <;> ring

/-- Every point in any of the 32 guarded closed chambers belongs to the closure
of that chamber's strict region. This includes coalescence of corners at t = 1. -/
theorem o51_clippingChamber_mem_closure {large : Bool} {j l : Fin 4} {x : ℝ × ℝ × ℝ}
    (hx : ∀ i, 0 ≤ o51ClippingGuard large j l x i) :
    x ∈ closure {y | ∀ i, 0 < o51ClippingGuard large j l y i} := by
  obtain ⟨w, hw⟩ := o51_clippingChamber_strict_witness large j l
  exact clippingChamber_mem_closure hx hw (fun a _ i => o51_clippingGuard_affine large j l i x w a)

theorem o51_clippingChamber_isOpen (large : Bool) (j l : Fin 4) :
    IsOpen {y : ℝ × ℝ × ℝ | ∀ i, 0 < o51ClippingGuard large j l y i} := by
  apply clippingChamber_isOpen
  intro i
  fin_cases i
  · simpa [o51ClippingGuard] using (continuous_fst : Continuous (Prod.fst : ℝ × ℝ × ℝ → ℝ))
  · simp [o51ClippingGuard]; fun_prop
  · simp [o51ClippingGuard]; fun_prop
  · cases large <;> simp [o51ClippingGuard] <;> fun_prop
  · cases large <;> fin_cases j <;> simp [o51ClippingGuard, cornerOffset] <;> fun_prop
  · cases large <;> fin_cases j <;>
      norm_num [o51ClippingGuard, nextCornerGuard, cornerOffset] <;> fun_prop
  · cases large <;> fin_cases l <;> simp [o51ClippingGuard, cornerOffset] <;> fun_prop
  · cases large <;> fin_cases l <;>
      norm_num [o51ClippingGuard, nextCornerGuard, cornerOffset] <;> fun_prop

end O51Clipping

section MaskedMoments

open MAIS.PhaseSymmetry O51Moments

private def cornerRank (firstOrder : Bool) (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => if firstOrder then 2 else 1
  | 1 => 0
  | 2 => 3
  | _ => if firstOrder then 1 else 2

private def cornerLevel {R : Type*} [CommRing R] (a g b : R) (i : Fin 4) : R :=
  match i.val with
  | 0 => b
  | 1 => a + b
  | 2 => g + b
  | _ => a + (g + b)

private theorem cornerLevel_eq_from_rank (firstOrder : Bool) (a g b : ℝ) (i : Fin 4) :
    cornerLevel a g b i = b + cornerOffset firstOrder a g (cornerRank firstOrder i) := by
  cases firstOrder <;> fin_cases i <;> simp [cornerRank, cornerLevel, cornerOffset] <;> ring

private def maskedPower {R : Type*} [CommRing R]
    (firstOrder : Bool) (j : Fin 4) (a g b : R) (n : ℕ) (i : Fin 4) : R :=
  if cornerRank firstOrder i ≤ j then (cornerLevel a g b i) ^ n else 0

private theorem maskedPower_eq {firstOrder : Bool} {a g b : ℝ} {j : Fin 4}
    (horder : Antitone (cornerOffset firstOrder a g))
    (hactive : 0 ≤ b + cornerOffset firstOrder a g j)
    (hinactive : 0 ≤ nextCornerGuard firstOrder a g b j) {n : ℕ} (hn : 0 < n) (i : Fin 4) :
    maskedPower firstOrder j a g b n i = (relu (cornerLevel a g b i)) ^ n := by
  obtain ⟨ha, hn'⟩ := corner_signs_of_prefix horder hactive hinactive
  by_cases hi : cornerRank firstOrder i ≤ j
  · have hlevel : 0 ≤ cornerLevel a g b i := by
      rw [cornerLevel_eq_from_rank firstOrder]
      exact ha _ hi
    simp [maskedPower, hi, relu, max_eq_right hlevel]
  · have hlevel : cornerLevel a g b i ≤ 0 := by
      rw [cornerLevel_eq_from_rank firstOrder]
      exact hn' _ (lt_of_not_ge hi)
    simp [maskedPower, hi, relu, max_eq_left hlevel, zero_pow hn.ne']

private def maskedPredictionNumerator {R : Type*} [CommRing R]
    (S : R) (firstOrder : Bool) (j : Fin 4) (a g b : R) : R :=
  let p := maskedPower firstOrder j a g b
  12 * a * g * S ^ 2 * p 2 0 +
    4 * S * (1 - S) * (g * (p 3 1 - p 3 0) + a * (p 3 2 - p 3 0)) +
    (1 - S) ^ 2 * (p 4 3 - p 4 1 - p 4 2 + p 4 0)

private def maskedPredictionNumeratorDerivative {R : Type*} [CommRing R]
    (S : R) (firstOrder : Bool) (j : Fin 4) (a g b : R) : R :=
  let p := maskedPower firstOrder j a g b
  12 * g * S ^ 2 * p 2 0 +
    4 * S * (1 - S) * (3 * g * p 2 1 + (p 3 2 - p 3 0)) +
    4 * (1 - S) ^ 2 * (p 3 3 - p 3 1)

private theorem maskedRowNumerators_eq (S : ℝ) {firstOrder : Bool} {a g b : ℝ} {j : Fin 4}
    (horder : Antitone (cornerOffset firstOrder a g))
    (hactive : 0 ≤ b + cornerOffset firstOrder a g j)
    (hinactive : 0 ≤ nextCornerGuard firstOrder a g b j) :
    maskedPredictionNumerator S firstOrder j a g b = predictionNumerator S a g b ∧
      maskedPredictionNumeratorDerivative S firstOrder j a g b =
        predictionNumeratorDerivative S a g b := by
  have h2 := maskedPower_eq horder hactive hinactive (n := 2) (by decide)
  have h3 := maskedPower_eq horder hactive hinactive (n := 3) (by decide)
  have h4 := maskedPower_eq horder hactive hinactive (n := 4) (by decide)
  simp [maskedPredictionNumerator, maskedPredictionNumeratorDerivative, h2, h3, h4,
    cornerLevel, predictionNumerator, predictionNumeratorDerivative]

/-- The polynomial P of the chamber, with fixed corner masks. -/
def paperChamberP {R : Type*} [CommRing R] (S I : R) (large : Bool)
    (j l : Fin 4) (x : R × R × R) : R :=
  -(maskedPredictionNumeratorDerivative S (!large) j 1 (-x.1) x.2.1 -
    maskedPredictionNumerator S (!large) j 1 (-x.1) x.2.1 +
    I * (x.1 * maskedPredictionNumeratorDerivative S large l x.1 (-1) x.2.2 -
      maskedPredictionNumerator S large l x.1 (-1) x.2.2))

/-- The polynomial Q of the chamber, with fixed corner masks. -/
def paperChamberQ {R : Type*} [CommRing R] (S I : R) (large : Bool)
    (j l : Fin 4) (x : R × R × R) : R :=
  -2 * (maskedPredictionNumerator S (!large) j 1 (-x.1) x.2.1 +
    I * x.1 ^ 2 * maskedPredictionNumerator S large l x.1 (-1) x.2.2)

private theorem map_maskedPower {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (large : Bool) (j : Fin 4) (a g b : R) (n : ℕ) (i : Fin 4) :
    f (maskedPower large j a g b n i) =
      maskedPower large j (f a) (f g) (f b) n i := by
  by_cases hi : cornerRank large i ≤ j
  · simp only [maskedPower, if_pos hi, map_pow]
    fin_cases i <;> simp [cornerLevel]
  · simp [maskedPower, hi]

/-- The fixed corner masks give the identical P formula under evaluation
of a polynomial ring or any other ring homomorphism. -/
theorem map_paperChamberP {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (S I : R) (large : Bool) (j l : Fin 4) (x : R × R × R) :
    f (paperChamberP S I large j l x) =
      paperChamberP (f S) (f I) large j l (f x.1, f x.2.1, f x.2.2) := by
  simp [paperChamberP, maskedPredictionNumeratorDerivative, maskedPredictionNumerator,
    map_maskedPower, map_ofNat]

/-- The Q formula is preserved by the same coefficient and coordinate map. -/
theorem map_paperChamberQ {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (S I : R) (large : Bool) (j l : Fin 4) (x : R × R × R) :
    f (paperChamberQ S I large j l x) =
      paperChamberQ (f S) (f I) large j l (f x.1, f x.2.1, f x.2.2) := by
  simp [paperChamberQ, maskedPredictionNumerator, map_maskedPower, map_ofNat]

/-- The polynomial P and Q of each chamber agree with the unified moment
formulas on the entire weakly guarded chamber. -/
theorem paperChamberPQ_eq (S I : ℝ) {large : Bool} {j l : Fin 4} {x : MixedChart}
    (hw : ∀ i, 0 ≤ o51ClippingGuard large j l x i) :
    paperChamberP S I large j l x = paperP S I x ∧
      paperChamberQ S I large j l x = paperQ S I x := by
  have ht : 0 ≤ x.1 := hw 0
  have hside : 0 ≤ if large then x.1 - 1 else 1 - x.1 := hw 3
  have ho1 : Antitone (cornerOffset (!large) 1 (-x.1)) := by
    apply cornerOffset_antitone zero_le_one (neg_nonpos.mpr ht)
    cases large <;> simp at hside ⊢ <;> linarith
  have ho2 : Antitone (cornerOffset large x.1 (-1)) := by
    apply cornerOffset_antitone ht (by norm_num)
    cases large <;> simp at hside ⊢ <;> linarith
  obtain ⟨ht1, hu1⟩ := maskedRowNumerators_eq S (b := x.2.1) (j := j) ho1 (hw 4) (hw 5)
  obtain ⟨ht2, hu2⟩ := maskedRowNumerators_eq S (b := x.2.2) (j := l) ho2 (hw 6) (hw 7)
  simp [paperChamberP, paperChamberQ, paperP, paperQ, ht1, hu1, ht2, hu2]

@[fun_prop]
private theorem contDiff_maskedPower (firstOrder : Bool) (j : Fin 4) (n : ℕ) (i : Fin 4)
    {a g b : MixedChart → ℝ} (ha : ContDiff ℝ 1 a) (hg : ContDiff ℝ 1 g)
    (hb : ContDiff ℝ 1 b) :
    ContDiff ℝ 1 (fun x => maskedPower firstOrder j (a x) (g x) (b x) n i) := by
  by_cases h : cornerRank firstOrder i ≤ j
  · simp only [maskedPower, if_pos h]
    fin_cases i <;> simp only [cornerLevel] <;> fun_prop
  · simp only [maskedPower, if_neg h]
    fun_prop

@[fun_prop]
private theorem contDiff_maskedPredictionNumerator (S : ℝ) (firstOrder : Bool) (j : Fin 4)
    {a g b : MixedChart → ℝ} (ha : ContDiff ℝ 1 a) (hg : ContDiff ℝ 1 g)
    (hb : ContDiff ℝ 1 b) :
    ContDiff ℝ 1 (fun x => maskedPredictionNumerator S firstOrder j (a x) (g x) (b x)) := by
  dsimp only [maskedPredictionNumerator]
  fun_prop

@[fun_prop]
private theorem contDiff_maskedPredictionNumeratorDerivative (S : ℝ) (firstOrder : Bool)
    (j : Fin 4) {a g b : MixedChart → ℝ} (ha : ContDiff ℝ 1 a) (hg : ContDiff ℝ 1 g)
    (hb : ContDiff ℝ 1 b) :
    ContDiff ℝ 1
      (fun x => maskedPredictionNumeratorDerivative S firstOrder j (a x) (g x) (b x)) := by
  dsimp only [maskedPredictionNumeratorDerivative]
  fun_prop

theorem paperChamberP_contDiff (S I : ℝ) (large : Bool) (j l : Fin 4) :
    ContDiff ℝ 1 (paperChamberP S I large j l) := by
  unfold paperChamberP
  fun_prop

theorem paperChamberQ_contDiff (S I : ℝ) (large : Bool) (j l : Fin 4) :
    ContDiff ℝ 1 (paperChamberQ S I large j l) := by
  unfold paperChamberQ
  fun_prop

/-- The actual profiled gain and cutoff agree with their masked rational
formulas on the strict chamber. The earlier closure lemma then supplies
value and derivative agreement at weakly guarded points. -/
theorem paperChamber_branch_agreement {S I K penalty : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1) (hI : 0 ≤ I) (hpen : 0 < penalty) (hK : 0 < K)
    (large : Bool) (j l : Fin 4) :
    let P := paperChamberP S I large j l
    let Q := paperChamberQ S I large j l
    let V := {x : MixedChart | ∀ i, 0 < o51ClippingGuard large j l x i}
    EqOn (fun x => (P x) ^ 2)
      (fun x => mixedGain S I penalty x * (24 * x.1 * (Q x + 48 * penalty * x.1 ^ 3))) V ∧
    EqOn (fun x => (P x) ^ 2 - 24 * K * x.1 * Q x)
      (fun x => rayCutoff K (mixedCross S I x) (mixedPrediction S I x) (mixedInterference x) *
        (1152 * K * x.1 ^ 4)) V := by
  dsimp only
  let V := {x : MixedChart | ∀ i, 0 < o51ClippingGuard large j l x i}
  have ht (x : MixedChart) (hx : x ∈ V) : 0 < x.1 := hx 0
  have hPQ (x : MixedChart) (hx : x ∈ V) :
      paperChamberP S I large j l x = 24 * x.1 * mixedCross S I x ∧
        paperChamberQ S I large j l x = 24 * x.1 * mixedPrediction S I x := by
    obtain ⟨hP, hQ⟩ := paperChamberPQ_eq S I (fun i => (hx i).le)
    obtain ⟨hm, hd⟩ := paperPQ_eq hS hS' I x (ht x hx)
    exact ⟨hP.trans hm, hQ.trans hd⟩
  exact paper_branch_agreement (t := Prod.fst) (V := V) hK ht
    (fun x hx => mixed_denominator_pos hI hpen (ht x hx))
    (fun x hx => (hPQ x hx).1) (fun x hx => (hPQ x hx).2)

end MaskedMoments

section Threshold

variable {X : Type*} [TopologicalSpace X]

/-- Model-independent affine dependence on the interference penalty. -/
def penalized (loss interference : X → ℝ) (penalty : ℝ) (x : X) : ℝ :=
  loss x + penalty * interference x

/-- Strictly better configurations in a sequentially compact sublevel have a
subsequence limiting to a tie, if pure is globally optimal at the limit penalty. -/
theorem exists_threshold_tie_of_compact_sublevel
    {loss interference : X → ℝ} {limit B : ℝ} {Q : Set X}
    (hQ : IsSeqCompact Q) (hL : Continuous loss) (hR : Continuous interference)
    (hpureAtLimit : ∀ x, B ≤ penalized loss interference limit x)
    {θ : ℕ → X} {p : ℕ → ℝ} (hθ : ∀ n, θ n ∈ Q) (hp : Tendsto p atTop (𝓝 limit))
    (hbeats : ∀ n, penalized loss interference (p n) (θ n) < B) :
    ∃ x ∈ Q, penalized loss interference limit x = B ∧
      ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (θ ∘ u) atTop (𝓝 x) := by
  obtain ⟨x, hxQ, u, hu, hconv⟩ := hQ hθ
  have hp' : Tendsto (p ∘ u) atTop (𝓝 limit) := hp.comp hu.tendsto_atTop
  have hl : Tendsto (loss ∘ θ ∘ u) atTop (𝓝 (loss x)) :=
    (hL.continuousAt (x := x)).tendsto.comp hconv
  have hr : Tendsto (interference ∘ θ ∘ u) atTop (𝓝 (interference x)) :=
    (hR.continuousAt (x := x)).tendsto.comp hconv
  have he : Tendsto (fun n => penalized loss interference (p (u n)) (θ (u n))) atTop
      (𝓝 (penalized loss interference limit x)) := hl.add (hp'.mul hr)
  have hextra := le_of_tendsto' he (fun n => (hbeats (u n)).le)
  exact ⟨x, hxQ, le_antisymm hextra (hpureAtLimit x), u, hu, hconv⟩

/-- A fixed neighborhood with no strict improvement at a smaller penalty
excludes a pure limit. Nonnegative interference transports the neighborhood's
bound to the sequence of larger penalties. -/
theorem exists_mixed_threshold_tie_of_locally_ge
    {loss interference : X → ℝ} {lower limit B : ℝ} {Q : Set X}
    {pure : X → Prop}
    (hQ : IsSeqCompact Q) (hL : Continuous loss) (hR : Continuous interference)
    (hnonneg : ∀ x, 0 ≤ interference x) (hlower : lower < limit)
    (hpureAtLimit : ∀ x, B ≤ penalized loss interference limit x)
    (hnear : ∀ p ∈ Ioo lower limit, ∃ x ∈ Q, penalized loss interference p x < B)
    (hlocal : ∀ x, pure x → penalized loss interference limit x = B →
      ∀ᶠ y in 𝓝 x, B ≤ penalized loss interference lower y) :
    ∃ x ∈ Q, ¬ pure x ∧ penalized loss interference limit x = B := by
  let p : ℕ → ℝ := fun n => limit - (limit - lower) * (1 / 2 : ℝ) ^ (n + 1)
  have hp : ∀ n, p n ∈ Ioo lower limit := by
    intro n
    have hpow : (1 / 2 : ℝ) ^ (n + 1) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
    have hpos : 0 < (1 / 2 : ℝ) ^ (n + 1) := pow_pos (by norm_num) _
    have hgap : 0 < limit - lower := sub_pos.mpr hlower
    refine ⟨?_, ?_⟩
    · dsimp [p]
      linarith [mul_lt_mul_of_pos_left hpow hgap]
    · exact sub_lt_self _ (mul_pos hgap hpos)
  have hpConv : Tendsto p atTop (𝓝 limit) := by
    have hz : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hz' : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
      simpa only [pow_succ, zero_mul] using hz.mul (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    simpa only [p, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := limit)).sub (hz'.const_mul (limit - lower))
  choose θ hθQ hθbeats using fun n => hnear (p n) (hp n)
  obtain ⟨x, hxQ, hxtie, u, _, hconv⟩ :=
    exists_threshold_tie_of_compact_sublevel hQ hL hR hpureAtLimit hθQ hpConv hθbeats
  refine ⟨x, hxQ, ?_, hxtie⟩
  intro hxpure
  obtain ⟨n, hn⟩ := (hconv.eventually (hlocal x hxpure hxtie)).exists
  have hpen : lower ≤ p (u n) := (hp (u n)).1.le
  have hle : penalized loss interference lower (θ (u n)) ≤
      penalized loss interference (p (u n)) (θ (u n)) := by
    unfold penalized
    gcongr
    exact hnonneg _
  exact (hθbeats (u n)).not_ge (hn.trans hle)

/-- A strict local minimum at a smaller penalty also excludes a pure limit. -/
theorem exists_mixed_threshold_tie_of_local_exclusion
    {loss interference : X → ℝ} {lower limit B : ℝ} {Q : Set X}
    {pure : X → Prop}
    (hQ : IsSeqCompact Q) (hL : Continuous loss) (hR : Continuous interference)
    (hnonneg : ∀ x, 0 ≤ interference x) (hlower : lower < limit)
    (hpureAtLimit : ∀ x, B ≤ penalized loss interference limit x)
    (hpureBound : ∀ p x, pure x → B ≤ penalized loss interference p x)
    (hnear : ∀ p ∈ Ioo lower limit, ∃ x ∈ Q, penalized loss interference p x < B)
    (hlocal : ∀ x, pure x → penalized loss interference limit x = B →
      ∀ᶠ y in 𝓝 x, y ≠ x → B < penalized loss interference lower y) :
    ∃ x ∈ Q, ¬ pure x ∧ penalized loss interference limit x = B := by
  apply exists_mixed_threshold_tie_of_locally_ge hQ hL hR hnonneg hlower hpureAtLimit hnear
  intro x hx htie
  filter_upwards [hlocal x hx htie] with y hy
  by_cases hxy : y = x
  · subst y
    exact hpureBound lower x hx
  · exact (hy hxy).le

/-- If a positive threshold exceeds the pure local endpoint, a mixed tie is
forced. Only a compact interval of positive penalties needs uniform sublevels. -/
theorem threshold_eq_endpoint_or_mixed_tie
    {loss interference : X → ℝ} {endpoint limit B : ℝ} {pure : X → Prop}
    (hL : Continuous loss) (hR : Continuous interference)
    (hnonneg : ∀ x, 0 ≤ interference x) (hpos : 0 < limit) (hend : endpoint ≤ limit)
    (hpureAtLimit : ∀ x, B ≤ penalized loss interference limit x)
    (hpureBound : ∀ p x, pure x → B ≤ penalized loss interference p x)
    (hcompact : ∀ lower ∈ Ioo 0 limit, ∃ Q : Set X, IsSeqCompact Q ∧
      ∀ p ∈ Ioo lower limit, ∃ x ∈ Q, penalized loss interference p x < B)
    (hlocal : ∀ lower > endpoint, ∀ x, pure x → penalized loss interference limit x = B →
      ∀ᶠ y in 𝓝 x, y ≠ x → B < penalized loss interference lower y) :
    limit = endpoint ∨ ∃ x, ¬ pure x ∧ penalized loss interference limit x = B := by
  by_cases heq : limit = endpoint
  · exact Or.inl heq
  · have hhi : max 0 endpoint < limit := max_lt hpos (lt_of_le_of_ne hend (Ne.symm heq))
    let lower := (max 0 endpoint + limit) / 2
    have hlo : max 0 endpoint < lower := by dsimp [lower]; linarith
    have hhi' : lower < limit := by dsimp [lower]; linarith
    obtain ⟨Q, hQ, hnear⟩ := hcompact lower ⟨(le_max_left _ _).trans_lt hlo, hhi'⟩
    obtain ⟨x, _, hx⟩ := exists_mixed_threshold_tie_of_local_exclusion
      hQ hL hR hnonneg hhi' hpureAtLimit hpureBound hnear
      (hlocal lower ((le_max_right _ _).trans_lt hlo))
    exact Or.inr ⟨x, hx⟩

/-- Compactness controls the interference of every near-threshold
configuration with objective at most the pure baseline. -/
theorem near_threshold_interference_lt
    {X : Type*} [TopologicalSpace X] {loss interference : X → ℝ} {Q : Set X}
    (hQ : IsCompact Q) (hL : Continuous loss) (hR : Continuous interference)
    {threshold B maximum : ℝ}
    (hBaseline : ∀ x, B ≤ penalized loss interference threshold x)
    (hMaximum : ∀ x ∈ Q, penalized loss interference threshold x = B → interference x ≤ maximum)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ Ioo (threshold - δ) threshold, ∀ x ∈ Q,
      penalized loss interference p x ≤ B → interference x < maximum + ε := by
  let offending := Q ∩ {x | maximum + ε ≤ interference x}
  have hoc : IsCompact offending :=
    hQ.inter_right (isClosed_le continuous_const hR)
  by_cases hne : offending.Nonempty
  · have hE : Continuous (penalized loss interference threshold) :=
      hL.add (continuous_const.mul hR)
    obtain ⟨y, hy, hmin⟩ := hoc.exists_isMinOn hne hE.continuousOn
    have hgap : B < penalized loss interference threshold y := by
      refine lt_of_le_of_ne (hBaseline y) ?_
      intro heq
      have h := hMaximum y hy.1 heq.symm
      have hyR : maximum + ε ≤ interference y := hy.2
      linarith
    obtain ⟨z, _, hmax⟩ := hQ.exists_isMaxOn ⟨y, hy.1⟩ hR.continuousOn
    let R := max 1 (interference z)
    have hRp : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
    let δ := (penalized loss interference threshold y - B) / R
    have hδ : 0 < δ := div_pos (sub_pos.mpr hgap) hRp
    refine ⟨δ, hδ, ?_⟩
    intro p hp x hx hxE
    by_contra! hbad
    have hEy := hmin (show x ∈ offending from ⟨hx, hbad⟩)
    have hRbound : interference x ≤ R := (hmax hx).trans (le_max_right _ _)
    have hStep : (threshold - p) * interference x ≤ (threshold - p) * R :=
      mul_le_mul_of_nonneg_left hRbound (sub_nonneg.mpr hp.2.le)
    have hStrict : (threshold - p) * R < penalized loss interference threshold y - B := by
      have hdist : threshold - p < δ := by linarith [hp.1]
      exact (lt_div_iff₀ hRp).mp hdist
    have hdiff : penalized loss interference threshold x -
        penalized loss interference p x = (threshold - p) * interference x := by
      unfold penalized
      ring
    change penalized loss interference threshold y ≤ penalized loss interference threshold x at hEy
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro _ _ x hx _
    by_contra! hbad
    exact hne ⟨x, hx, hbad⟩

/-- Comparison with a maximizing threshold optimizer squeezes the left
secant between its interference and that of the near-threshold optimizer. -/
theorem threshold_secant_bounds
    {X : Type*} {loss interference : X → ℝ} {threshold p B : ℝ}
    {x y : X} (hp : p < threshold)
    (hy : penalized loss interference threshold y = B)
    (hx : B ≤ penalized loss interference threshold x)
    (hmin : penalized loss interference p x ≤ penalized loss interference p y) :
    interference y ≤ (B - penalized loss interference p x) / (threshold - p) ∧
      (B - penalized loss interference p x) / (threshold - p) ≤ interference x := by
  have hpos := sub_pos.mpr hp
  constructor
  · apply (le_div_iff₀ hpos).2
    unfold penalized at *
    nlinarith only [hy, hmin]
  · apply (div_le_iff₀ hpos).2
    unfold penalized at *
    nlinarith only [hx]

/-- The secant formulation of the first-order transition identity in
Section 5.3. The upper bound applies to any left optimizer in the compact
sublevel, including when the threshold optimizer is pure. -/
theorem threshold_left_secants_approximate_max_interference
    {X : Type*} [TopologicalSpace X] {loss interference : X → ℝ} {Q : Set X}
    (hQ : IsCompact Q) (hL : Continuous loss) (hR : Continuous interference)
    {threshold B : ℝ} {y : X}
    (hy : penalized loss interference threshold y = B)
    (hyR : 0 ≤ interference y)
    (hBaseline : ∀ x, B ≤ penalized loss interference threshold x)
    (hMaximum : ∀ x ∈ Q, penalized loss interference threshold x = B →
      interference x ≤ interference y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ Ioo (threshold - δ) threshold, ∀ x ∈ Q,
      penalized loss interference p x ≤ penalized loss interference p y →
      interference y ≤ (B - penalized loss interference p x) / (threshold - p) ∧
        (B - penalized loss interference p x) / (threshold - p) < interference y + ε := by
  obtain ⟨δ, hδ, hh⟩ := near_threshold_interference_lt hQ hL hR hBaseline hMaximum he
  refine ⟨δ, hδ, ?_⟩
  intro p hp x hx hmin
  have hyB : penalized loss interference p y ≤ B := by
    have h := mul_nonneg (sub_nonneg.mpr hp.2.le) hyR
    unfold penalized at hy ⊢
    nlinarith only [h, hy]
  obtain ⟨hlo, hhi⟩ := threshold_secant_bounds hp.2 hy (hBaseline x) hmin
  exact ⟨hlo, hhi.trans_lt (hh p hp x hx (hmin.trans hyB))⟩

/-- Positive penalties at which a configuration beats the pure baseline,
together with zero to make the set nonempty even when pure always wins. -/
def beatingPenalties {X : Type*} (loss interference : X → ℝ) (B : ℝ) : Set ℝ :=
  insert 0 {p | 0 < p ∧ ∃ x, penalized loss interference p x < B}

/-- The positive domain below the cutoff is exactly the strict improvement
region. Every individual strict improvement persists to a larger penalty. -/
theorem beats_pure_iff_lt_sup {X : Type*} {loss interference : X → ℝ} {B p : ℝ}
    (hR : ∀ x, 0 ≤ interference x)
    (hbound : BddAbove (beatingPenalties loss interference B))
    (hp : 0 < p) :
    (∃ x, penalized loss interference p x < B) ↔
      p < sSup (beatingPenalties loss interference B) := by
  constructor
  · rintro ⟨x, hx⟩
    let gap := B - penalized loss interference p x
    have hgap : 0 < gap := sub_pos.mpr hx
    have hden : 0 < interference x + 1 := by linarith [hR x]
    let δ := gap / (interference x + 1)
    have hδ : 0 < δ := div_pos hgap hden
    have hgap' : δ * (interference x + 1) = gap :=
      (div_mul_cancel₀ _ hden.ne')
    have hstep : penalized loss interference (p + δ) x < B := by
      have he : penalized loss interference (p + δ) x =
          penalized loss interference p x + δ * interference x := by
        unfold penalized
        ring
      rw [he]
      dsimp only [gap] at hgap'
      nlinarith only [hgap', hδ]
    have hi : p + δ ∈ beatingPenalties loss interference B :=
      Set.mem_insert_of_mem _ ⟨add_pos hp hδ, x, hstep⟩
    exact (lt_add_of_pos_right p hδ).trans_le (le_csSup hbound hi)
  · intro hp'
    have hn : (beatingPenalties loss interference B).Nonempty := ⟨0, Set.mem_insert _ _⟩
    have hExists : ∃ q ∈ beatingPenalties loss interference B, p < q := by
      by_contra! hnone
      exact hp'.not_ge (csSup_le hn hnone)
    obtain ⟨q, hq, hpq⟩ := hExists
    rcases Set.mem_insert_iff.mp hq with he | ⟨_, x, hx⟩
    · exact False.elim (hp.not_gt (he ▸ hpq))
    · refine ⟨x, lt_of_le_of_lt ?_ hx⟩
      unfold penalized
      gcongr
      exact hR x

/-- A positive-interference network tied with pure at a positive penalty at
or above the cutoff necessarily ties at the cutoff itself. -/
theorem positive_interference_tie_le_sup {X : Type*} {loss interference : X → ℝ}
    {B p : ℝ} {x : X} (hR : ∀ x, 0 ≤ interference x)
    (hbound : BddAbove (beatingPenalties loss interference B))
    (hp : 0 < p) (hxR : 0 < interference x)
    (hTie : penalized loss interference p x = B) :
    p ≤ sSup (beatingPenalties loss interference B) := by
  by_contra! h
  have hc : 0 ≤ sSup (beatingPenalties loss interference B) :=
    le_csSup hbound (Set.mem_insert _ _)
  let q := (p + sSup (beatingPenalties loss interference B)) / 2
  have hq : 0 < q := by dsimp [q]; linarith
  have hqp : q < p := by dsimp [q]; linarith
  have hl : penalized loss interference q x < B := by
    have hgap := mul_pos (sub_pos.mpr hqp) hxR
    unfold penalized at hTie ⊢
    nlinarith only [hgap, hTie]
  exact (not_lt_of_ge (show sSup (beatingPenalties loss interference B) ≤ q by
    dsimp [q]; linarith)) ((beats_pure_iff_lt_sup hR hbound hq).1 ⟨x, hl⟩)

end Threshold

end
end MAIS.O51Candidates

#print axioms MAIS.O51Candidates.stationaryRatio_of_localMax_on_chamberClosure
#print axioms MAIS.O51Candidates.clippingChamber_mem_closure
#print axioms MAIS.O51Candidates.o51_clippingChamber_covers
#print axioms MAIS.O51Candidates.o51_clippingChamber_mem_closure
#print axioms MAIS.O51Candidates.paperChamberPQ_eq
#print axioms MAIS.O51Candidates.paperChamber_branch_agreement
#print axioms MAIS.O51Candidates.paper_branch_agreement
#print axioms MAIS.O51Candidates.isGreatest_candidateGains_of_chart_max
#print axioms MAIS.O51Candidates.profiled_ray_global_stationary
#print axioms MAIS.O51Candidates.cutoff_ray_global_tie_stationary
#print axioms MAIS.O51Candidates.threshold_eq_endpoint_or_mixed_tie
#print axioms MAIS.O51Candidates.threshold_left_secants_approximate_max_interference
#print axioms MAIS.O51Candidates.beats_pure_iff_lt_sup
#print axioms MAIS.O51Candidates.positive_interference_tie_le_sup
