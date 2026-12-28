import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.OpenMapping

/-!
A finite output is an unordered set. Both parts of Vietoris continuity
are required, including at collisions. No traversal or branch labels are
assumed to vary continuously.
-/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace RootPassage
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure Stable (A : X → Finset ℂ) : Prop where
  hit : ∀ U : Set ℂ, IsOpen U → IsOpen {x | ∃ z ∈ A x, z ∈ U}
  stay : ∀ U : Set ℂ, IsOpen U → IsOpen {x | ∀ z ∈ A x, z ∈ U}

theorem Stable.comp {A : X → Finset ℂ} (h : Stable A) {u : Y → X} (hu : Continuous u) :
    Stable (fun y => A (u y)) :=
  ⟨fun U hU => (h.hit U hU).preimage hu, fun U hU => (h.stay U hU).preimage hu⟩

theorem singleton_stable {f : X → ℂ} (hf : Continuous f) :
    Stable (fun x => {f x}) := by
  constructor <;> intro U hU <;>
    simp only [Finset.mem_singleton, exists_eq_left, forall_eq] <;>
    exact hU.preimage hf

theorem roots_stable {n : ℕ} (hn : 0 < n) :
    Stable (fun z : ℂ => Polynomial.nthRootsFinset n z) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro U hU
    have e : {x : ℂ | ∃ z ∈ Polynomial.nthRootsFinset n x, z ∈ U} =
        (fun z : ℂ => z^n) '' U := by
      ext x
      simp only [mem_ofPred_eq, Polynomial.mem_nthRootsFinset hn, mem_image]
      simp only [and_comm]
    rw [e]
    exact (Complex.isOpenQuotientMap_pow n).isOpenMap U hU
  · intro U hU
    have e : {x : ℂ | ∀ z ∈ Polynomial.nthRootsFinset n x, z ∈ U} =
        ((fun z : ℂ => z^n) '' Uᶜ)ᶜ := by
      ext x
      simp only [mem_ofPred_eq, Polynomial.mem_nthRootsFinset hn, mem_compl_iff, mem_image]
      grind
    rw [e]
    have hc : IsClosedMap (fun z : ℂ => z^n) := by
      simpa using (Polynomial.X ^ n : Polynomial ℂ).isClosedMap_eval
    exact (hc _ hU.isClosed_compl).isOpen_compl

theorem roots_card (n : ℕ) (x : ℂ) :
    (Polynomial.nthRootsFinset n x).card ≤ n := by
  classical
  unfold Polynomial.nthRootsFinset
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n x)

theorem label_locally {A : X → Finset ℂ} (ha : Stable A)
    {g : X × ℂ → ℂ} (hc : ∀ x, ∀ z ∈ A x, ContinuousAt g (x,z))
    {D : Finset ℂ} (hd : ∀ x, ∀ z ∈ A x, g (x,z) ∈ D) (x : X) :
    ∀ᶠ y in 𝓝 x, (A y).image (fun w => g (y,w)) = (A x).image (fun z => g (x,z)) := by
  have local_sep : ∀ z ∈ A x, ∃ U : Set X, ∃ V : Set ℂ,
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ z ∈ V ∧
      ∀ y ∈ U, ∀ w ∈ A y, w ∈ V → g (y,w) = g (x,z) := by
    intro z hz
    let E := (D : Set ℂ) \ {g (x,z)}
    have ho : IsOpen Eᶜ := (D.finite_toSet.sdiff).isClosed.isOpen_compl
    have hs : g ⁻¹' Eᶜ ∈ 𝓝 (x,z) := (hc x z hz) (ho.mem_nhds (by simp [E]))
    obtain ⟨U,V,hU,hx,hV,hh,hsub⟩ := mem_nhds_prod_iff'.mp hs
    refine ⟨U,V,hU,hx,hV,hh,?_⟩
    intro y hy w hw hv
    by_contra hne
    exact hsub (show (y,w) ∈ U ×ˢ V from ⟨hy,hv⟩) ⟨hd y w hw,hne⟩
  choose! U V hU hx hV hz he using local_sep
  let W := ⋃ z ∈ A x, V z
  have hw : IsOpen W := isOpen_biUnion fun z h => hV z h
  have hall : ∀ᶠ y in 𝓝 x, ∀ z ∈ A x, y ∈ U z ∧ ∃ w ∈ A y, w ∈ V z := by
    refine (eventually_all_finite (A x).finite_toSet).mpr ?_
    intro z h
    refine Filter.Eventually.and ((hU z h).mem_nhds (hx z h)) ?_
    exact (ha.hit _ (hV z h)).mem_nhds (show ∃ w ∈ A x, w ∈ V z from ⟨z,h,hz z h⟩)
  have hin : ∀ᶠ y in 𝓝 x, ∀ w ∈ A y, w ∈ W :=
    (ha.stay W hw).mem_nhds (show ∀ z ∈ A x, z ∈ W from fun z h =>
      mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨h,hz z h⟩⟩)
  filter_upwards [hall,hin] with y hy hsub
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨z,hzv⟩ := mem_iUnion.mp (hsub w hw)
    obtain ⟨h,hv⟩ := mem_iUnion.mp hzv
    exact ⟨z,h,(he z h y (hy z h).1 w hw hv).symm⟩
  · rintro ⟨z,h,rfl⟩
    obtain ⟨hu,w,h1,h2⟩ := hy z h
    exact ⟨w,h1,he z h y hu w h1 h2⟩

theorem label_constant [PreconnectedSpace X] {A : X → Finset ℂ} (ha : Stable A)
    {g : X × ℂ → ℂ} (hc : ∀ x, ∀ z ∈ A x, ContinuousAt g (x,z))
    {D : Finset ℂ} (hd : ∀ x, ∀ z ∈ A x, g (x,z) ∈ D) (x y : X) :
    (A x).image (fun w => g (x,w)) = (A y).image (fun z => g (y,z)) := by
  let f := fun t => (A t).image (fun z => g (t,z))
  have h : IsClopen {t | f t = f y} := by
    have ho : IsOpen {t | f t = f y} := by
      refine isOpen_iff_mem_nhds.mpr ?_
      intro t ht
      filter_upwards [label_locally ha hc hd t] with s hs
      exact hs.trans ht
    have hk : IsClosed {t | f t = f y} := by
      refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
      intro t ht
      filter_upwards [label_locally ha hc hd t] with s hs
      exact fun e => ht (hs.symm.trans e)
    exact ⟨hk,ho⟩
  have eq := h.eq_univ ⟨y,rfl⟩
  exact show x ∈ {t | f t = f y} by rw [eq]; exact mem_univ _


def corrected (n : ℕ) (u z : ℂ) :=
  z / Complex.exp (Complex.log (z ^ n / u) / n)

theorem good_slit {u z : ℂ} (h : ‖z - u‖ < ‖u‖) : z / u ∈ Complex.slitPlane := by
  have hu : u ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  have ht : ‖z / u - 1‖ < 1 := by
    rw [div_sub_one hu, norm_div, div_lt_one (norm_pos_iff.mpr hu)]
    exact h
  rw [Complex.mem_slitPlane_iff]
  left
  have hh := (Complex.abs_re_le_norm _).trans_lt ht
  rw [Complex.sub_re, Complex.one_re, abs_lt] at hh
  linarith

theorem corrected_pow {n : ℕ} (hn : 0 < n) {u z : ℂ} (h : ‖z ^ n - u‖ < ‖u‖) :
    corrected n u z ^ n = u := by
  have hz := Complex.slitPlane_ne_zero (good_slit h)
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hu : u ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  unfold corrected
  rw [div_pow, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ hn', Complex.exp_log hz,
    div_eq_iff hz, mul_div_cancel₀ _ hu]

theorem corrected_cont {n : ℕ} {p : X → ℂ} (hp : Continuous p)
    {x : X} {z : ℂ} (h : ‖z ^ n - p x‖ < ‖p x‖) :
    ContinuousAt (fun q : X × ℂ => corrected n (p q.1) q.2) (x,z) := by
  have hu : p x ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  have ht : ContinuousAt (fun q : X × ℂ => q.2 ^ n / p q.1) (x,z) :=
    (continuous_snd.continuousAt.pow n).div (hp.comp continuous_fst).continuousAt hu
  have hl : ContinuousAt (fun q : X × ℂ => Complex.log (q.2 ^ n / p q.1)) (x,z) :=
    ht.clog (good_slit h)
  exact continuous_snd.continuousAt.div
    (Complex.continuous_exp.continuousAt.comp (hl.div_const _)) (Complex.exp_ne_zero _)


def occupied (n : ℕ) (S : Finset ℂ) (r : ℂ) : Finset ℂ :=
  S.image (fun z => corrected n (r^n) z / r)

theorem occupied_constant [PreconnectedSpace X] {n : ℕ} (hn : 0 < n)
    {A : X → Finset ℂ} (ha : Stable A) {r : X → ℂ} (hr : Continuous r)
    (hb : ∀ x, ∀ z ∈ A x, ‖z ^ n - r x ^ n‖ < ‖r x ^ n‖) (x y : X) :
    occupied n (A x) (r x) = occupied n (A y) (r y) := by
  unfold occupied
  refine label_constant ha
    (g := fun q => corrected n (r q.1 ^ n) q.2 / r q.1)
    ?_ (D := Polynomial.nthRootsFinset n 1) ?_ x y
  · intro t z hz
    have ht := hb t z hz
    have hu : r t ^ n ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt ht)
    have hx : r t ≠ 0 := fun h => hu (by rw [h,zero_pow hn.ne'])
    exact (corrected_cont (hr.pow n) (x := t) ht).div (hr.comp continuous_fst).continuousAt hx
  · intro t z hz
    have ht := hb t z hz
    have hu : r t ^ n ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt ht)
    rw [Polynomial.mem_nthRootsFinset hn, div_pow, corrected_pow hn ht, div_self hu]

theorem orbit_bound {D : Finset ℂ} {h : ℕ} {a ζ : ℂ} (ha : a ∈ D) (hne : a ≠ 0)
    (hζ : IsPrimitiveRoot ζ h) (step : ∀ b ∈ D, b * ζ ∈ D) :
    h ≤ D.card := by
  have hs : ∀ i : ℕ, a * ζ^i ∈ D := by
    intro i
    induction i with
    | zero => simpa using ha
    | succ i hi => rw [pow_succ, ← mul_assoc]; exact step _ hi
  rw [← Finset.card_range h]
  refine Finset.card_le_card_of_injOn (fun i => a * ζ^i) (fun i _ => hs i) ?_
  intro i hi j hj e
  exact hζ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (mul_left_cancel₀ hne e)

/-- Closing a parameter path permutes the actual occupied sectors. The output
may have collisions or extra points. We only assume the strict error gap. -/
theorem loop_bound [PreconnectedSpace X] {n : ℕ} (hn : 0 < n)
    {A : X → Finset ℂ} (ha : Stable A) {r : X → ℂ} (hr : Continuous r)
    (hb : ∀ x, ∀ z ∈ A x, ‖z ^ n - r x ^ n‖ < ‖r x ^ n‖)
    (x y : X) (hx : (A x).Nonempty) (hy : A y = A x)
    (he : r y ^ n = r x ^ n) {h : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ h)
    (turn : r y = r x * ζ) : h ≤ (occupied n (A x) (r x)).card := by
  obtain ⟨z,hz⟩ := hx
  have hh := hb x z hz
  have hu : r x ^ n ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hh)
  have hx0 : r x ≠ 0 := fun hh => hu (by rw [hh,zero_pow hn.ne'])
  have hy0 : r y ≠ 0 := fun hh => hu (by rw [← he,hh,zero_pow hn.ne'])
  have hz0 : corrected n (r x ^ n) z ≠ 0 := by
    intro h
    apply hu
    rw [← corrected_pow hn hh,h,zero_pow hn.ne']
  refine orbit_bound (Finset.mem_image_of_mem (fun w => corrected n (r x ^ n) w / r x) hz)
    (div_ne_zero hz0 hx0) hζ ?_
  intro b hmem
  rw [occupied_constant hn ha hr hb x y] at hmem
  rw [hy] at hmem
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hmem
  refine Finset.mem_image.mpr ⟨w,hw,?_⟩
  rw [he]
  have hz' : ζ ≠ 0 := fun e => hy0 (by rw [turn,e,mul_zero])
  rw [turn]
  field_simp

/-- A vertical change of budget at a fixed input cannot release old
occupied components before the allowed disc reaches zero. -/
theorem retain [PreconnectedSpace X] {n : ℕ} (hn : 0 < n)
    {A : X → Finset ℂ} (ha : Stable A) {r : ℂ}
    (hb : ∀ x, ∀ z ∈ A x, ‖z ^ n - r ^ n‖ < ‖r ^ n‖) (x y : X) :
    (occupied n (A x) r).card ≤ (A y).card := by
  rw [occupied_constant hn ha (r := fun _ => r) continuous_const hb x y]
  exact Finset.card_image_le


/-- The two real-polynomial costs are the squares of these residuals. -/
def cost (n : ℕ) (p : ℂ → ℂ) (w z : ℂ) := ‖z ^ (n*2) - p w‖

def turn (w : ℂ) := w ^ 2
def flat (w : ℂ) := (‖w‖ : ℂ) ^ 2

def Fits (n : ℕ) (p : ℂ → ℂ) (b : ℝ) (m : ℕ) : Prop :=
  ∃ A : ℂ → Finset ℂ, Stable A ∧ (∀ w, (A w).Nonempty) ∧
    (∀ w, ∀ z ∈ A w, cost n p w z ≤ b) ∧ (∀ w, (A w).card ≤ m)

/-- Every input sees identical costs up to a rotation fixing zero. -/
theorem same_slices {n : ℕ} (hn : 0 < n) (w : ℂ) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ z, cost n turn w (a*z) = cost n flat w z := by
  by_cases hw : w = 0
  · exact ⟨1,norm_one,fun z => by simp [cost,turn,flat,hw]⟩
  have hh : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (w / (‖w‖ : ℂ)) hn
  have han : ‖a‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg a) hn.ne',
      ← norm_pow, ha, norm_div, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hw)]
  have h : a^(n*2) * flat w = turn w := by
    unfold flat turn
    rw [pow_mul,ha,← mul_pow,div_mul_cancel₀ _ hh]
  refine ⟨a,han,?_⟩
  intro z
  unfold cost
  rw [mul_pow, ← h, ← mul_sub, norm_mul, norm_pow, han, one_pow, one_mul]

theorem flat_one {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) : Fits n flat b 1 := by
  let f := fun w : ℂ => ((‖w‖ ^ (n : ℝ)⁻¹ : ℝ) : ℂ)
  have hf : Continuous f :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const (q := (n : ℝ)⁻¹) (by positivity)).comp continuous_norm)
  refine ⟨fun w => {f w}, singleton_stable hf,fun w => Finset.singleton_nonempty _,
    ?_,fun w => (Finset.card_singleton _).le⟩
  intro w z hz
  obtain rfl := Finset.mem_singleton.mp hz
  unfold cost flat f
  rwa [pow_mul, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne',
    sub_self, norm_zero]

theorem turn_upper {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) : Fits n turn b n := by
  refine ⟨fun w => Polynomial.nthRootsFinset n w,roots_stable hn,?_,?_,roots_card n⟩
  · intro w
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq w hn
    exact ⟨z,(Polynomial.mem_nthRootsFinset hn _).mpr hz⟩
  · intro w z hz
    unfold cost turn
    rwa [pow_mul,(Polynomial.mem_nthRootsFinset hn _).mp hz,sub_self,norm_zero]


theorem circle_orbit {n : ℕ} (hn : 0 < n) {A : ℂ → Finset ℂ} (ha : Stable A)
    (hnz : ∀ w, (A w).Nonempty) {R : ℂ}
    (hb : ∀ w, ‖w‖ = ‖R‖ ^ n → ∀ z ∈ A w, cost n turn w z < ‖w ^ 2‖) :
    n ≤ (occupied (n*2) (A (R ^ n)) R).card := by
  let u := 2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)
  let r := fun t : ℝ => R * Complex.exp ((t : ℂ) * u)
  let w := fun t => (r t) ^ n
  have hr : Continuous r := by unfold r; fun_prop
  have hw : Continuous w := hr.pow n
  have hζ : IsPrimitiveRoot (Complex.exp u) n := Complex.isPrimitiveRoot_exp n hn.ne'
  have h0 : r 0 = R := by simp [r]
  have h1 : r 1 = R * Complex.exp u := by simp [r]
  have e : w 1 = w 0 := by
    unfold w
    rw [h0,h1,mul_pow,hζ.pow_eq_one,mul_one]
  have he : r 1 ^ (n*2) = r 0 ^ (n*2) := by
    rw [pow_mul,pow_mul]
    exact congrArg (fun a => a^2) e
  have H : ∀ t, ∀ z ∈ A (w t), ‖z ^ (n*2) - r t ^ (n*2)‖ < ‖r t ^ (n*2)‖ := by
    intro t z hz
    have heq : ‖w t‖ = ‖R‖^n := by
      have hu : (t : ℂ) * u = ((t * (2 * Real.pi) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        simp only [u,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,
          Complex.ofReal_ofNat]
        ring
      unfold w r
      rw [norm_pow,norm_mul,hu,Complex.norm_exp_ofReal_mul_I,mul_one]
    rw [pow_mul (r t)]
    exact hb (w t) heq z hz
  have h := loop_bound (Nat.mul_pos hn (by decide : 0 < 2)) (ha.comp hw) hr H 0 1
    (hnz _) (congrArg A e) he hζ (by rw [h0,h1])
  simpa only [w,h0] using h

theorem turn_exact {n m : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) :
    Fits n turn b m ↔ n ≤ m := by
  constructor
  · rintro ⟨A,hA,hne,he,hc⟩
    let R : ℂ := ((b+1 : ℝ) : ℂ)
    have hR : ‖R‖ = b + 1 := Complex.norm_of_nonneg (by linarith)
    have hg : ∀ w, ‖w‖ = ‖R‖ ^ n → ∀ z ∈ A w, cost n turn w z < ‖w ^ 2‖ := by
      intro w hw z hz
      apply (he w z hz).trans_lt
      rw [norm_pow,hw,hR,← pow_mul]
      exact lt_of_lt_of_le (by linarith : b < b+1)
        (le_self_pow₀ (by linarith) (Nat.mul_pos hn (by decide : 0 < 2)).ne')
    exact (circle_orbit hn hA hne hg).trans (Finset.card_image_le.trans (hc _))
  · intro hm
    obtain ⟨A,hA,hne,he,hc⟩ := turn_upper hn hb
    exact ⟨A,hA,hne,he,fun w => (hc w).trans hm⟩


def HausdorffContinuous (A : X → Finset ℂ) : Prop :=
  ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, Metric.hausdorffDist (A x : Set ℂ) (A y) < ε

theorem stable_iff_hausdorff {A : X → Finset ℂ} (hne : ∀ x, (A x).Nonempty) :
    Stable A ↔ HausdorffContinuous A := by
  constructor
  · intro h x ε he
    have hp := half_pos he
    have hf : ∀ᶠ y in 𝓝 x, ∀ z ∈ A x, ∃ w ∈ A y, w ∈ Metric.ball z (ε/2) := by
      refine (eventually_all_finite (A x).finite_toSet).mpr ?_
      intro z hz
      exact (h.hit _ Metric.isOpen_ball).mem_nhds
        (show ∃ w ∈ A x, w ∈ Metric.ball z (ε/2) from
          ⟨z,hz,Metric.mem_ball_self hp⟩)
    let U := ⋃ z ∈ A x, Metric.ball z (ε/2)
    have hu : IsOpen U := isOpen_biUnion fun z _ => Metric.isOpen_ball
    have hr : ∀ᶠ y in 𝓝 x, ∀ w ∈ A y, w ∈ U :=
      (h.stay U hu).mem_nhds (show ∀ z ∈ A x, z ∈ U from fun z hz =>
        mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hz,Metric.mem_ball_self hp⟩⟩)
    filter_upwards [hf,hr] with y hy hr'
    refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist hp.le ?_ ?_) (half_lt_self he)
    · intro z hz
      obtain ⟨w,hw,h⟩ := hy z hz
      exact ⟨w,hw,(dist_comm z w).le.trans (Metric.mem_ball.mp h).le⟩
    · intro w hw
      obtain ⟨z,hz⟩ := mem_iUnion.mp (hr' w hw)
      obtain ⟨ht,h⟩ := mem_iUnion.mp hz
      exact ⟨z,ht,(Metric.mem_ball.mp h).le⟩
  · intro h
    have hf : ∀ x y, Metric.hausdorffEDist (A x : Set ℂ) (A y) ≠ ⊤ := fun x y =>
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (hne x) (hne y) (A x).finite_toSet.isBounded (A y).finite_toSet.isBounded
    constructor
    · intro U hU
      refine isOpen_iff_mem_nhds.mpr ?_
      rintro x ⟨z,hz,hzu⟩
      obtain ⟨ε,he,hsub⟩ := Metric.isOpen_iff.mp hU z hzu
      filter_upwards [h x ε he] with y hy
      obtain ⟨w,hw,ht⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hz hy (hf x y)
      exact ⟨w,hw,hsub (Metric.mem_ball.mpr ((dist_comm w z).le.trans_lt ht))⟩
    · intro U hU
      refine isOpen_iff_mem_nhds.mpr ?_
      intro x hx
      have hall : ∀ᶠ y in 𝓝 x, ∀ z ∈ A x,
          ∀ w : ℂ, dist w z ≤ Metric.hausdorffDist (A x : Set ℂ) (A y) → w ∈ U := by
        refine (eventually_all_finite (A x).finite_toSet).mpr ?_
        intro z hz
        obtain ⟨ε,he,hsub⟩ := Metric.isOpen_iff.mp hU z (hx z hz)
        filter_upwards [h x ε he] with y hy
        exact fun w hw => hsub (Metric.mem_ball.mpr (hw.trans_lt hy))
      have hnear : ∀ᶠ y in 𝓝 x, ∀ z ∈ A x,
          ∀ w ∈ A y, w ∉ U → Metric.hausdorffDist (A x : Set ℂ) (A y) < dist w z := by
        filter_upwards [hall] with y hy
        exact fun z hz w _ hw => lt_of_not_ge fun hs => hw (hy z hz w hs)
      filter_upwards [hnear] with y hy
      intro w hw
      by_contra hwu
      obtain ⟨z,hz,hzmin⟩ := (A x).exists_min_image (dist w) (hne x)
      have hl := hy z hz w hw hwu
      rw [Metric.hausdorffDist_comm] at hl
      obtain ⟨u,hu,ht⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hw hl (hf y x)
      exact (not_lt_of_ge (hzmin u hu)) ht

/-- The turn can be made at one stage and the output can be read at
a different stage. Both families may include arbitrary collisions. -/
theorem loop_then_retain [PreconnectedSpace X] [PreconnectedSpace Y]
    {n : ℕ} (hn : 0 < n) {A : X → Finset ℂ} (ha : Stable A)
    {r : X → ℂ} (hr : Continuous r)
    (hb : ∀ x, ∀ z ∈ A x, ‖z ^ n - r x ^ n‖ < ‖r x ^ n‖)
    (x y : X) (hx : (A x).Nonempty) (hy : A y = A x)
    (he : r y ^ n = r x ^ n) {h : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ h)
    (turn : r y = r x * ζ)
    {C : Y → Finset ℂ} (hc : Stable C)
    (hd : ∀ u, ∀ z ∈ C u, ‖z ^ n - r x ^ n‖ < ‖r x ^ n‖)
    (u v : Y) (hi : C u = A x) : h ≤ (C v).card := by
  have h₁ := loop_bound hn ha hr hb x y hx hy he hζ turn
  rw [← hi] at h₁
  exact h₁.trans (retain hn hc hd u v)

def FitsSquared (n : ℕ) (p : ℂ → ℂ) (b : ℝ) (m : ℕ) : Prop :=
  ∃ A : ℂ → Finset ℂ, HausdorffContinuous A ∧ (∀ w, (A w).Nonempty) ∧
    (∀ w, ∀ z ∈ A w, cost n p w z ^ 2 ≤ b^2) ∧ (∀ w, (A w).card ≤ m)

theorem fits_iff {n m : ℕ} {p : ℂ → ℂ} {b : ℝ} (hb : 0 ≤ b) :
    FitsSquared n p b m ↔ Fits n p b m := by
  constructor
  · rintro ⟨A,hA,he,hb',hc⟩
    refine ⟨A,(stable_iff_hausdorff he).mpr hA,he,?_,hc⟩
    intro w z hz
    nlinarith [hb' w z hz]
  · rintro ⟨A,hA,he,hb',hc⟩
    exact ⟨A,(stable_iff_hausdorff he).mp hA,he,
      fun w z hz => pow_le_pow_left₀ (norm_nonneg _) (hb' w z hz) 2,hc⟩

/-- For each n, square moduli of polynomials on four real coordinates.
Complete cost landscapes at each input agree up to rotation.
For any finite tolerance, one model admits a singleton and the other
requires n distinct positions even with completely unlabelled outputs. -/
theorem four_coordinates {n : ℕ} (hn : 0 < n) :
    (∀ w, ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ z, cost n turn w (a*z) ^ 2 = cost n flat w z ^ 2) ∧
    ∀ b : ℝ, 0 ≤ b → FitsSquared n flat b 1 ∧
      ∀ m, (FitsSquared n turn b m ↔ n ≤ m) := by
  constructor
  · intro w
    obtain ⟨a,ha,h⟩ := same_slices hn w
    exact ⟨a,ha,fun z => congrArg (fun x : ℝ => x ^ 2) (h z)⟩
  · intro b hb
    exact ⟨(fits_iff hb).mpr (flat_one hn hb),fun _ => (fits_iff hb).trans (turn_exact hn hb)⟩

end RootPassage
