module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

/-!
# Scalar Interval Covering, Greedy Witnesses, and Multiset Counting

Formalizes the combinatorial and scalar interval-covering core of
`StructureCompetition/MATRIX-POLYNOMIAL.md` (§2 and §5):
- Closed intervals in `ℝ` with `EReal` endpoints (allowing unbounded intervals) and
  `δ`-enlargement.
- Minimum scalar cover number `minCoverCount`.
- Greedy interval witness theorem on `ℝ` and on `[-R, R]`, including the sphere
  endpoint refinement `z 0 = -R`, `z (τ - 1) = R` when `τ ≥ 2`.
- Exact multiset counts:
  `|{ w : Fin n → Fin τ | Monotone w }| = Nat.choose (n + τ - 1) n`,
  sphere count `Nat.choose (n + τ - 1) n - Nat.choose (n + τ - 3) n`,
  and block-composition counts.
- Monotone sorting enlargement and monotone clipping lemmas.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

open Set Finset

/-- A nonempty closed interval in `ℝ` with `EReal` endpoints `lo ≤ hi`,
allowing `-∞` and `+∞`. -/
structure ClosedInterval where
  lo : EReal
  hi : EReal
  le : lo ≤ hi
  lo_lt_top : lo < ⊤
  bot_lt_hi : ⊥ < hi

namespace ClosedInterval

/-- The underlying subset of `ℝ`. -/
def toSet (I : ClosedInterval) : Set ℝ :=
  { x : ℝ | I.lo ≤ (x : EReal) ∧ (x : EReal) ≤ I.hi }

@[simp]
lemma mem_toSet {I : ClosedInterval} {x : ℝ} :
    x ∈ I.toSet ↔ I.lo ≤ (x : EReal) ∧ (x : EReal) ≤ I.hi := Iff.rfl

lemma isClosed_toSet (I : ClosedInterval) : IsClosed I.toSet := by
  have h1 : IsClosed { x : ℝ | I.lo ≤ (x : EReal) } := by
    cases h : I.lo with
    | bot => simp
    | top => exact absurd h (ne_of_lt I.lo_lt_top)
    | coe r =>
      have : { x : ℝ | (r : EReal) ≤ (x : EReal) } = Set.Ici r := by
        ext x; simp [EReal.coe_le_coe_iff]
      rw [this]; exact isClosed_Ici
  have h2 : IsClosed { x : ℝ | (x : EReal) ≤ I.hi } := by
    cases h : I.hi with
    | bot => exact absurd h (ne_of_gt I.bot_lt_hi)
    | top => simp
    | coe s =>
      have : { x : ℝ | (x : EReal) ≤ (s : EReal) } = Set.Iic s := by
        ext x; simp [EReal.coe_le_coe_iff]
      rw [this]; exact isClosed_Iic
  exact h1.inter h2

/-- Enlarging a closed interval by `δ ≥ 0` on both sides. -/
noncomputable def enlarge (I : ClosedInterval) (δ : ℝ) (hδ : 0 ≤ δ) : ClosedInterval where
  lo := I.lo + ((-δ : ℝ) : EReal)
  hi := I.hi + (δ : EReal)
  le := by
    have h1 : I.lo + ((-δ : ℝ) : EReal) ≤ I.lo := by
      have hneg : ((-δ : ℝ) : EReal) ≤ (0 : EReal) :=
        EReal.coe_le_coe_iff.mpr (neg_nonpos.mpr hδ)
      simpa using add_le_add_right hneg I.lo
    have h2 : I.lo ≤ I.hi + (δ : EReal) := by
      have hpos : (0 : EReal) ≤ (δ : EReal) := EReal.coe_le_coe_iff.mpr hδ
      exact I.le.trans (by simpa using add_le_add_right hpos I.hi)
    exact h1.trans h2
  lo_lt_top := by
    cases h : I.lo with
    | bot => simp
    | top => exact absurd h (ne_of_lt I.lo_lt_top)
    | coe r =>
      rw [← EReal.coe_add]
      exact EReal.coe_lt_top _
  bot_lt_hi := by
    cases h : I.hi with
    | bot => exact absurd h (ne_of_gt I.bot_lt_hi)
    | top => simp
    | coe r =>
      rw [← EReal.coe_add]
      exact EReal.bot_lt_coe _

lemma mem_enlarge_iff {I : ClosedInterval} {δ : ℝ} (hδ : 0 ≤ δ) {x : ℝ} :
    x ∈ (I.enlarge δ hδ).toSet ↔
      (I.lo ≤ ((x + δ : ℝ) : EReal) ∧ ((x - δ : ℝ) : EReal) ≤ I.hi) := by
  simp only [mem_toSet, enlarge]
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · cases h : I.lo with
      | bot => simp
      | top => exact absurd h (ne_of_lt I.lo_lt_top)
      | coe r =>
        rw [h, ← EReal.coe_add, EReal.coe_le_coe_iff] at hlo
        rw [EReal.coe_le_coe_iff]; linarith
    · cases h : I.hi with
      | bot => exact absurd h (ne_of_gt I.bot_lt_hi)
      | top => simp
      | coe r =>
        rw [h, ← EReal.coe_add, EReal.coe_le_coe_iff] at hhi
        rw [EReal.coe_le_coe_iff]; linarith
  · rintro ⟨hlo, hhi⟩
    constructor
    · cases h : I.lo with
      | bot => simp
      | top => exact absurd h (ne_of_lt I.lo_lt_top)
      | coe r =>
        rw [h, EReal.coe_le_coe_iff] at hlo
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
    · cases h : I.hi with
      | bot => exact absurd h (ne_of_gt I.bot_lt_hi)
      | top => simp
      | coe r =>
        rw [h, EReal.coe_le_coe_iff] at hhi
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

lemma subset_enlarge (I : ClosedInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    I.toSet ⊆ (I.enlarge δ hδ).toSet := by
  intro x hx
  rw [mem_enlarge_iff hδ]
  refine ⟨hx.1.trans (EReal.coe_le_coe_iff.mpr (by linarith)),
    (EReal.coe_le_coe_iff.mpr (by linarith)).trans hx.2⟩

lemma enlarge_mono {I J : ClosedInterval} (hsub : I.toSet ⊆ J.toSet) {δ : ℝ} (hδ : 0 ≤ δ) :
    (I.enlarge δ hδ).toSet ⊆ (J.enlarge δ hδ).toSet := by
  have hlo : J.lo ≤ I.lo := by
    cases hI : I.lo with
    | bot =>
      cases hJ : J.lo with
      | bot => exact le_rfl
      | top => exact absurd hJ (ne_of_lt J.lo_lt_top)
      | coe rJ =>
        have hex : ∃ x : ℝ, x < rJ ∧ (x : EReal) ≤ I.hi := by
          cases hIh : I.hi with
          | bot => exact absurd hIh (ne_of_gt I.bot_lt_hi)
          | top => exact ⟨rJ - 1, by linarith, le_top⟩
          | coe rI => exact ⟨min (rJ - 1) rI, lt_of_le_of_lt (min_le_left _ _) (by linarith),
              EReal.coe_le_coe_iff.mpr (min_le_right _ _)⟩
        obtain ⟨x, hxlt, hxhi⟩ := hex
        have hxI : x ∈ I.toSet := ⟨by rw [hI]; exact bot_le, hxhi⟩
        have hxJ := hsub hxI
        rw [mem_toSet, hJ, EReal.coe_le_coe_iff] at hxJ
        linarith
    | top => exact absurd hI (ne_of_lt I.lo_lt_top)
    | coe rI =>
      have hrI : rI ∈ I.toSet := ⟨by rw [hI], by rw [← hI]; exact I.le⟩
      exact (hsub hrI).1
  have hhi : I.hi ≤ J.hi := by
    cases hI : I.hi with
    | bot => exact absurd hI (ne_of_gt I.bot_lt_hi)
    | top =>
      cases hJ : J.hi with
      | top => exact le_rfl
      | bot => exact absurd hJ (ne_of_gt J.bot_lt_hi)
      | coe rJ =>
        have hex : ∃ x : ℝ, rJ < x ∧ I.lo ≤ (x : EReal) := by
          cases hIl : I.lo with
          | top => exact absurd hIl (ne_of_lt I.lo_lt_top)
          | bot => exact ⟨rJ + 1, by linarith, bot_le⟩
          | coe rI => exact ⟨max (rJ + 1) rI, lt_of_lt_of_le (by linarith) (le_max_left _ _),
              EReal.coe_le_coe_iff.mpr (le_max_right _ _)⟩
        obtain ⟨x, hxgt, hxlo⟩ := hex
        have hxI : x ∈ I.toSet := ⟨hxlo, by rw [hI]; exact le_top⟩
        have hxJ := hsub hxI
        rw [mem_toSet, hJ, EReal.coe_le_coe_iff] at hxJ
        linarith
    | coe rI =>
      have hrI : rI ∈ I.toSet := ⟨by rw [← hI]; exact I.le, by rw [hI]⟩
      exact (hsub hrI).2
  intro x hx
  rw [mem_enlarge_iff hδ] at hx ⊢
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

/-- Clip a real number `x` to the closed interval `I`. -/
noncomputable def clip (I : ClosedInterval) (x : ℝ) : ℝ :=
  let y := if I.lo = ⊥ then x else max I.lo.toReal x
  if I.hi = ⊤ then y else min I.hi.toReal y

lemma clip_mem (I : ClosedInterval) (x : ℝ) : I.clip x ∈ I.toSet := by
  unfold clip
  cases hlo : I.lo with
  | top => exact absurd hlo (ne_of_lt I.lo_lt_top)
  | bot =>
    cases hhi : I.hi with
    | bot => exact absurd hhi (ne_of_gt I.bot_lt_hi)
    | top => simp [mem_toSet, hlo, hhi]
    | coe s =>
      simp only [mem_toSet, hlo, hhi, ↓reduceIte, EReal.coe_ne_top, EReal.toReal_coe,
        bot_le, true_and, EReal.coe_le_coe_iff]
      exact min_le_left s x
  | coe r =>
    cases hhi : I.hi with
    | bot => exact absurd hhi (ne_of_gt I.bot_lt_hi)
    | top =>
      simp only [mem_toSet, hlo, hhi, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe,
        le_top, and_true, EReal.coe_le_coe_iff]
      exact le_max_left r x
    | coe s =>
      have hrs : r ≤ s := by
        have := I.le
        rw [hlo, hhi, EReal.coe_le_coe_iff] at this
        exact this
      simp only [mem_toSet, hlo, hhi, EReal.coe_ne_bot, EReal.coe_ne_top, ↓reduceIte,
        EReal.toReal_coe, EReal.coe_le_coe_iff]
      exact ⟨le_min hrs (le_max_left r x), min_le_left s (max r x)⟩

lemma clip_mono {I J : ClosedInterval} (hlo : I.lo ≤ J.lo) (hhi : I.hi ≤ J.hi)
    {x y : ℝ} (hxy : x ≤ y) : I.clip x ≤ J.clip y := by
  unfold clip
  have h1 : (if I.lo = ⊥ then x else max I.lo.toReal x) ≤
      (if J.lo = ⊥ then y else max J.lo.toReal y) := by
    cases hIl : I.lo with
    | top => exact absurd hIl (ne_of_lt I.lo_lt_top)
    | bot =>
      cases hJl : J.lo with
      | top => exact absurd hJl (ne_of_lt J.lo_lt_top)
      | bot => simpa using hxy
      | coe rJ =>
        simp only [↓reduceIte, EReal.coe_ne_bot, EReal.toReal_coe]
        exact hxy.trans (le_max_right rJ y)
    | coe rI =>
      cases hJl : J.lo with
      | top => exact absurd hJl (ne_of_lt J.lo_lt_top)
      | bot => rw [hIl, hJl] at hlo; exact absurd hlo (by simp)
      | coe rJ =>
        rw [hIl, hJl, EReal.coe_le_coe_iff] at hlo
        simp only [EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe]
        exact max_le_max hlo hxy
  cases hIh : I.hi with
  | bot => exact absurd hIh (ne_of_gt I.bot_lt_hi)
  | top =>
    cases hJh : J.hi with
    | bot => exact absurd hJh (ne_of_gt J.bot_lt_hi)
    | top => simpa [hIh, hJh] using h1
    | coe sJ => rw [hIh, hJh] at hhi; exact absurd hhi (by simp)
  | coe sI =>
    cases hJh : J.hi with
    | bot => exact absurd hJh (ne_of_gt J.bot_lt_hi)
    | top =>
      simp only [EReal.coe_ne_top, ↓reduceIte, EReal.toReal_coe]
      exact (min_le_right sI _).trans h1
    | coe sJ =>
      rw [hIh, hJh, EReal.coe_le_coe_iff] at hhi
      simp only [EReal.coe_ne_top, ↓reduceIte, EReal.toReal_coe]
      exact min_le_min hhi h1

lemma abs_clip_sub_le (I : ClosedInterval) {δ : ℝ} (hδ : 0 ≤ δ) {x : ℝ}
    (hx : x ∈ (I.enlarge δ hδ).toSet) : |I.clip x - x| ≤ δ := by
  rw [mem_enlarge_iff hδ] at hx
  rcases hx with ⟨hxlo, hxhi⟩
  unfold clip
  cases hlo : I.lo with
  | top => exact absurd hlo (ne_of_lt I.lo_lt_top)
  | bot =>
    cases hhi : I.hi with
    | bot => exact absurd hhi (ne_of_gt I.bot_lt_hi)
    | top => simp [hδ]
    | coe s =>
      rw [hhi, EReal.coe_le_coe_iff] at hxhi
      simp only [↓reduceIte, EReal.coe_ne_top, EReal.toReal_coe, abs_le]
      constructor
      · have : x - δ ≤ min s x := le_min (by linarith) (by linarith)
        linarith
      · have : min s x ≤ x + δ := (min_le_right s x).trans (by linarith)
        linarith
  | coe r =>
    rw [hlo, EReal.coe_le_coe_iff] at hxlo
    cases hhi : I.hi with
    | bot => exact absurd hhi (ne_of_gt I.bot_lt_hi)
    | top =>
      simp only [EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe, abs_le]
      constructor
      · linarith [le_max_right r x]
      · exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
    | coe s =>
      rw [hhi, EReal.coe_le_coe_iff] at hxhi
      simp only [EReal.coe_ne_bot, EReal.coe_ne_top, ↓reduceIte, EReal.toReal_coe, abs_le]
      constructor
      · have : x - δ ≤ min s (max r x) :=
          le_min (by linarith) ((by linarith : x - δ ≤ x).trans (le_max_right r x))
        linarith
      · have : min s (max r x) ≤ x + δ :=
          (min_le_right s _).trans (max_le (by linarith) (by linarith))
        linarith

end ClosedInterval

/-! ### Minimum Scalar Cover Number and Greedy Witness Theorem -/

/-- A finite subcover of `S ⊆ ℝ` by intervals from `F : ι → ClosedInterval`. -/
def IsIntervalCover {ι : Type*} (F : ι → ClosedInterval) (S : Set ℝ) (T : Finset ι) : Prop :=
  S ⊆ ⋃ i ∈ T, (F i).toSet

/-- Minimum number of intervals from `F` needed to cover `S`. -/
noncomputable def minCoverCount {ι : Type*} [Fintype ι]
    (F : ι → ClosedInterval) (S : Set ℝ) : ℕ :=
  sInf { k : ℕ | ∃ T : Finset ι, T.card = k ∧ IsIntervalCover F S T }

lemma minCoverCount_le_of_cover {ι : Type*} [Fintype ι]
    (F : ι → ClosedInterval) (S : Set ℝ) {T : Finset ι} (hT : IsIntervalCover F S T) :
    minCoverCount F S ≤ T.card :=
  Nat.sInf_le ⟨T, rfl, hT⟩

lemma exists_minCover {ι : Type*} [Fintype ι]
    (F : ι → ClosedInterval) (S : Set ℝ) (hcov : IsIntervalCover F S Finset.univ) :
    ∃ T : Finset ι, T.card = minCoverCount F S ∧ IsIntervalCover F S T :=
  Nat.sInf_mem (s := { k : ℕ | ∃ T : Finset ι, T.card = k ∧ IsIntervalCover F S T })
    ⟨Fintype.card ι, Finset.univ, Finset.card_univ, hcov⟩

lemma minCoverCount_pos_of_nonempty {ι : Type*} [Fintype ι]
    (F : ι → ClosedInterval) {S : Set ℝ} (hS : S.Nonempty)
    (hcov : IsIntervalCover F S Finset.univ) :
    0 < minCoverCount F S := by
  obtain ⟨T, hTcard, hTcov⟩ := exists_minCover F S hcov
  rw [← hTcard]
  obtain ⟨x, hx⟩ := hS
  have hx' := hTcov hx
  simp only [Set.mem_iUnion, exists_prop] at hx'
  obtain ⟨i, hi, _⟩ := hx'
  exact Finset.card_pos.mpr ⟨i, hi⟩

/-- If there are `k` points in `S` such that no single interval `F i` contains two of them,
then any cover of `S` has cardinality at least `k`. -/
lemma card_ge_of_separated_witnesses {ι : Type*} (F : ι → ClosedInterval) (S : Set ℝ)
    {k : ℕ} (z : Fin k → ℝ) (hzS : ∀ a, z a ∈ S)
    (hsep : ∀ i (a b : Fin k), z a ∈ (F i).toSet → z b ∈ (F i).toSet → a = b)
    {T : Finset ι} (hT : IsIntervalCover F S T) :
    k ≤ T.card := by
  classical
  have hpick : ∀ a : Fin k, ∃ i ∈ T, z a ∈ (F i).toSet := by
    intro a
    have ha := hT (hzS a)
    simp only [Set.mem_iUnion, exists_prop] at ha
    exact ha
  choose φ hφT hφmem using hpick
  have hinj : Function.Injective φ := by
    intro a b hab
    exact hsep (φ a) a b (hφmem a) (hab ▸ hφmem b)
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ T.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun a _ => hφT a)

/-- Helper: among all intervals in `F` containing `w`, pick one with maximal `hi`. -/
private lemma exists_max_hi_covering {ι : Type*} [Fintype ι]
    (F : ι → ClosedInterval) {w : ℝ} (hw : ∃ i, w ∈ (F i).toSet) :
    ∃ i, w ∈ (F i).toSet ∧ ∀ j, w ∈ (F j).toSet → (F j).hi ≤ (F i).hi := by
  classical
  let s : Finset ι := Finset.univ.filter (fun i => w ∈ (F i).toSet)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hw
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => (F i).hi) hs
  exact ⟨i, (Finset.mem_filter.mp hi).2, fun j hj =>
    hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩

/-- Helper: given a finite set of `EReal` values and a real `r`, there exists `w > r` strictly
smaller than every finite element of the set that is strictly greater than `r`. -/
private lemma exists_just_above {ι : Type*} [Fintype ι]
    (g : ι → EReal) (r : ℝ) :
    ∃ w : ℝ, r < w ∧ ∀ i, (r : EReal) < g i → (w : EReal) < g i := by
  classical
  let s : Finset ℝ :=
    (Finset.univ.filter fun i : ι => (r : EReal) < g i ∧ g i < ⊤).image (fun i => (g i).toReal)
  by_cases hs : s.Nonempty
  · obtain ⟨m, hm, hmin⟩ := s.exists_min_image id hs
    have hrm : r < m := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨_, hgt, hlt⟩ := Finset.mem_filter.mp hi
      cases hg : g i with
      | bot => rw [hg] at hgt; exact absurd hgt (by simp)
      | top => rw [hg] at hlt; exact absurd hlt (lt_irrefl _)
      | coe x =>
        rw [hg, EReal.coe_lt_coe_iff] at hgt
        simpa [hg] using hgt
    refine ⟨(r + m) / 2, by linarith, fun i hgi => ?_⟩
    cases hg : g i with
    | bot => rw [hg] at hgi; exact absurd hgi (by simp)
    | top => exact EReal.coe_lt_top _
    | coe x =>
      rw [hg, EReal.coe_lt_coe_iff] at hgi
      have hx : x ∈ s := by
        refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩, ?_⟩
        · rw [hg, EReal.coe_lt_coe_iff]; exact hgi
        · rw [hg]; exact EReal.coe_lt_top _
        · simp [hg]
      have hmx : m ≤ x := hmin x hx
      rw [EReal.coe_lt_coe_iff]
      linarith
  · refine ⟨r + 1, by linarith, fun i hgi => ?_⟩
    cases hg : g i with
    | bot => rw [hg] at hgi; exact absurd hgi (by simp)
    | top => exact EReal.coe_lt_top _
    | coe x =>
      rw [hg, EReal.coe_lt_coe_iff] at hgi
      exfalso
      apply hs
      refine ⟨x, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩, ?_⟩⟩
      · rw [hg, EReal.coe_lt_coe_iff]; exact hgi
      · rw [hg]; exact EReal.coe_lt_top _
      · simp [hg]

/-- **Greedy Interval Witness Theorem on a Compact Interval `[a, b]`** (§2 & §5).
Given a finite family `F` of closed intervals covering `[a, b]` (`a ≤ b`), there exist
`τ = minCoverCount F (Icc a b)` strictly increasing witnesses `z : Fin τ → ℝ` in `[a, b]`
such that no single interval `F i` contains two distinct witnesses.
Moreover, `z 0 = a`, and if `τ ≥ 2` we may take `z ⟨τ - 1, _⟩ = b`. -/
theorem greedy_witnesses_Icc {ι : Type*} [Fintype ι]
    (F : ι → ClosedInterval) {a b : ℝ} (hab : a ≤ b)
    (hcov : IsIntervalCover F (Set.Icc a b) Finset.univ) :
    let τ := minCoverCount F (Set.Icc a b)
    ∃ z : Fin τ → ℝ, StrictMono z ∧ (∀ k, z k ∈ Set.Icc a b) ∧
      (∀ i (p q : Fin τ), z p ∈ (F i).toSet → z q ∈ (F i).toSet → p = q) ∧
      (∀ h0 : 0 < τ, z ⟨0, h0⟩ = a) ∧
      (∀ h2 : 2 ≤ τ, z ⟨τ - 1, by omega⟩ = b) := by
  classical
  have hbuild : ∀ (m : ℕ) (w : ℝ), a ≤ w → w ≤ b →
      (Finset.univ.filter fun j : ι => (w : EReal) ≤ (F j).hi).card ≤ m →
      ∃ (k : ℕ) (z : Fin (k + 1) → ℝ) (idx : Fin (k + 1) → ι),
        StrictMono z ∧
        z 0 = w ∧
        (∀ t, z t ∈ Set.Icc w b) ∧
        (∀ t, z t ∈ (F (idx t)).toSet) ∧
        (b : EReal) ≤ (F (idx ⟨k, Nat.lt_succ_self k⟩)).hi ∧
        (∀ i (p q : Fin (k + 1)), z p ∈ (F i).toSet → z q ∈ (F i).toSet → p = q) ∧
        (Set.Icc w b ⊆ ⋃ t : Fin (k + 1), (F (idx t)).toSet) := by
    intro m
    induction m with
    | zero =>
      intro w haw hwb hcard
      have hw : w ∈ ⋃ i ∈ (Finset.univ : Finset ι), (F i).toSet := hcov ⟨haw, hwb⟩
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and] at hw
      obtain ⟨i, hi⟩ := hw
      have hmem : i ∈ Finset.univ.filter (fun j : ι => (w : EReal) ≤ (F j).hi) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2⟩
      have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    | succ m ih =>
      intro w haw hwb hcard
      have hw_ex : ∃ i, w ∈ (F i).toSet := by
        have hw := hcov ⟨haw, hwb⟩
        simp only [Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and] at hw
        exact hw
      obtain ⟨i₀, hi₀mem, hi₀max⟩ := exists_max_hi_covering F hw_ex
      by_cases hreach : (b : EReal) ≤ (F i₀).hi
      · refine ⟨0, fun _ => w, fun _ => i₀, ?_, rfl, ?_, ?_, hreach, ?_, ?_⟩
        · intro p q hpq; fin_cases p; fin_cases q; exact absurd hpq (lt_irrefl _)
        · intro _; exact ⟨le_rfl, hwb⟩
        · intro _; exact hi₀mem
        · intro _ p q _ _; exact Fin.ext (by have := p.2; have := q.2; omega)
        · intro x ⟨hwx, hxb⟩
          refine Set.mem_iUnion.mpr ⟨0, ?_⟩
          exact ⟨hi₀mem.1.trans (EReal.coe_le_coe_iff.mpr hwx),
            (EReal.coe_le_coe_iff.mpr hxb).trans hreach⟩
      · push Not at hreach
        cases hr₀ : (F i₀).hi with
        | bot => exact absurd hr₀ (ne_of_gt (F i₀).bot_lt_hi)
        | top => rw [hr₀] at hreach; exact absurd hreach (not_lt_of_ge le_top)
        | coe r₀ =>
          rw [hr₀, EReal.coe_lt_coe_iff] at hreach
          have hwr₀ : w ≤ r₀ := by
            have := hi₀mem.2; rw [hr₀, EReal.coe_le_coe_iff] at this; exact this
          obtain ⟨w₁, hr₀w₁, hw₁lt⟩ := exists_just_above (fun j => (F j).lo) r₀
          let w' := min w₁ b
          have hr₀w' : r₀ < w' := lt_min hr₀w₁ hreach
          have haw' : a ≤ w' := haw.trans (hwr₀.trans (le_of_lt hr₀w'))
          have hw'b : w' ≤ b := min_le_right w₁ b
          have hcard' : (Finset.univ.filter fun j : ι => (w' : EReal) ≤ (F j).hi).card ≤ m := by
            have hsub : (Finset.univ.filter fun j : ι => (w' : EReal) ≤ (F j).hi) ⊂
                (Finset.univ.filter fun j : ι => (w : EReal) ≤ (F j).hi) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun j hj => ?_, ?_⟩
              · rw [Finset.mem_filter] at hj ⊢
                exact ⟨hj.1, (EReal.coe_le_coe_iff.mpr (hwr₀.trans (le_of_lt hr₀w'))).trans hj.2⟩
              · intro heq
                have hi₀_in : i₀ ∈ Finset.univ.filter (fun j : ι => (w : EReal) ≤ (F j).hi) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀mem.2⟩
                rw [← heq, Finset.mem_filter] at hi₀_in
                have hle := hi₀_in.2
                rw [hr₀, EReal.coe_le_coe_iff] at hle
                linarith
            have hlt := Finset.card_lt_card hsub
            omega
          obtain ⟨k', z', idx', hmono', hz'0, hz'mem, hidx'mem, hreach', hsep', hcov'⟩ :=
            ih w' haw' hw'b hcard'
          let z : Fin (k' + 2) → ℝ := Fin.cons w z'
          let idx : Fin (k' + 2) → ι := Fin.cons i₀ idx'
          have hww' : w < w' := lt_of_le_of_lt hwr₀ hr₀w'
          have hmono : StrictMono z := by
            intro p q hpq
            cases p using Fin.cases with
            | zero =>
              cases q using Fin.cases with
              | zero => exact absurd hpq (lt_irrefl _)
              | succ q' =>
                simp only [z, Fin.cons_zero, Fin.cons_succ]
                exact lt_of_lt_of_le hww' (hz'mem q').1
            | succ p' =>
              cases q using Fin.cases with
              | zero => exact absurd hpq (not_lt.mpr (Fin.zero_le _))
              | succ q' =>
                simp only [z, Fin.cons_succ]
                exact hmono' (Fin.succ_lt_succ_iff.mp hpq)
          refine ⟨k' + 1, z, idx, hmono, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · intro t
            cases t using Fin.cases with
            | zero => exact ⟨le_rfl, hwb⟩
            | succ t' =>
              simp only [z, Fin.cons_succ]
              exact ⟨(le_of_lt hww').trans (hz'mem t').1, (hz'mem t').2⟩
          · intro t
            cases t using Fin.cases with
            | zero => exact hi₀mem
            | succ t' => exact hidx'mem t'
          · exact hreach'
          · intro i p q hp hq
            cases p using Fin.cases with
            | zero =>
              cases q using Fin.cases with
              | zero => rfl
              | succ q' =>
                exfalso
                simp only [z, Fin.cons_zero, Fin.cons_succ] at hp hq
                have hhi : (F i).hi ≤ (F i₀).hi := hi₀max i hp
                have hq' : (w' : EReal) ≤ (z' q' : EReal) :=
                  EReal.coe_le_coe_iff.mpr (hz'mem q').1
                have hqhi : (z' q' : EReal) ≤ (F i).hi := hq.2
                have hlt : (F i₀).hi < (w' : EReal) := by
                  rw [hr₀, EReal.coe_lt_coe_iff]; exact hr₀w'
                exact not_lt_of_ge (hq'.trans (hqhi.trans hhi)) hlt
            | succ p' =>
              cases q using Fin.cases with
              | zero =>
                exfalso
                simp only [z, Fin.cons_zero, Fin.cons_succ] at hp hq
                have hhi : (F i).hi ≤ (F i₀).hi := hi₀max i hq
                have hp' : (w' : EReal) ≤ (z' p' : EReal) :=
                  EReal.coe_le_coe_iff.mpr (hz'mem p').1
                have hphi : (z' p' : EReal) ≤ (F i).hi := hp.2
                have hlt : (F i₀).hi < (w' : EReal) := by
                  rw [hr₀, EReal.coe_lt_coe_iff]; exact hr₀w'
                exact not_lt_of_ge (hp'.trans (hphi.trans hhi)) hlt
              | succ q' =>
                simp only [z, Fin.cons_succ] at hp hq
                exact congrArg Fin.succ (hsep' i p' q' hp hq)
          · intro x ⟨hwx, hxb⟩
            by_cases hxr₀ : x ≤ r₀
            · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
              simp only [idx, Fin.cons_zero, ClosedInterval.mem_toSet]
              exact ⟨hi₀mem.1.trans (EReal.coe_le_coe_iff.mpr hwx),
                by rw [hr₀, EReal.coe_le_coe_iff]; exact hxr₀⟩
            · push Not at hxr₀
              by_cases hxw' : w' ≤ x
              · obtain ⟨t', ht'⟩ := Set.mem_iUnion.mp (hcov' ⟨hxw', hxb⟩)
                exact Set.mem_iUnion.mpr ⟨t'.succ, ht'⟩
              · push Not at hxw'
                refine Set.mem_iUnion.mpr ⟨1, ?_⟩
                change x ∈ (F (idx' 0)).toSet
                have hlo_le : (F (idx' 0)).lo ≤ (r₀ : EReal) := by
                  by_contra hgt
                  push Not at hgt
                  have hlt := hw₁lt (idx' 0) hgt
                  have hw'lt : (w' : EReal) < (F (idx' 0)).lo :=
                    lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (min_le_left w₁ b)) hlt
                  have hmem0 := hidx'mem 0
                  rw [hz'0] at hmem0
                  exact not_lt_of_ge hmem0.1 hw'lt
                have hhi_ge : (x : EReal) ≤ (F (idx' 0)).hi := by
                  have hmem0 := hidx'mem 0
                  rw [hz'0] at hmem0
                  exact (EReal.coe_le_coe_iff.mpr (le_of_lt hxw')).trans hmem0.2
                exact ⟨hlo_le.trans (EReal.coe_le_coe_iff.mpr (le_of_lt hxr₀)), hhi_ge⟩
  obtain ⟨k, z, idx, hmono, hz0, hzmem, _, _, hsep, hcov_z⟩ :=
    hbuild (Fintype.card ι) a le_rfl hab (Finset.card_filter_le _ _)
  let T : Finset ι := Finset.univ.image idx
  have hTcov : IsIntervalCover F (Set.Icc a b) T := by
    intro x hx
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hcov_z hx)
    exact Set.mem_iUnion.mpr ⟨idx t, Set.mem_iUnion.mpr ⟨Finset.mem_image_of_mem idx (Finset.mem_univ t), ht⟩⟩
  have hle : minCoverCount F (Set.Icc a b) ≤ k + 1 :=
    (minCoverCount_le_of_cover F _ hTcov).trans
      ((Finset.card_image_le).trans (by simp))
  have hge : k + 1 ≤ minCoverCount F (Set.Icc a b) := by
    obtain ⟨Tmin, hTmin_card, hTmin_cov⟩ := exists_minCover F (Set.Icc a b) hcov
    rw [← hTmin_card]
    exact card_ge_of_separated_witnesses F (Set.Icc a b) z hzmem hsep hTmin_cov
  have hτeq : minCoverCount F (Set.Icc a b) = k + 1 := le_antisymm hle hge
  let zFinal : Fin (k + 1) → ℝ := fun t =>
    if 1 ≤ k ∧ t.1 = k then b else z t
  have hzFinal_mono : StrictMono zFinal := by
    intro p q hpq
    simp only [zFinal]
    have hpk : p.1 < k := Nat.lt_of_lt_of_le hpq (Nat.lt_succ_iff.mp q.2)
    have hpnk : ¬ (1 ≤ k ∧ p.1 = k) := fun h => absurd h.2 (ne_of_lt hpk)
    rw [ite_eq_right hpnk]
    split_ifs with hqk
    · exact lt_of_lt_of_le (hmono hpq) (hzmem q).2
    · exact hmono hpq
  have hzFinal_mem : ∀ t, zFinal t ∈ Set.Icc a b := by
    intro t
    simp only [zFinal]
    split_ifs
    · exact ⟨hab, le_rfl⟩
    · exact hzmem t
  have hzFinal_sep : ∀ i (p q : Fin (k + 1)),
      zFinal p ∈ (F i).toSet → zFinal q ∈ (F i).toSet → p = q := by
    intro i p q hp hq
    by_contra hne
    wlog hpq : p < q generalizing p q
    · exact this q p hq hp (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hpq) (Ne.symm hne))
    have hpk : p.1 < k := Nat.lt_of_lt_of_le hpq (Nat.lt_succ_iff.mp q.2)
    have hpnk : ¬ (1 ≤ k ∧ p.1 = k) := fun h => absurd h.2 (ne_of_lt hpk)
    simp only [zFinal, ite_eq_right hpnk] at hp
    simp only [zFinal] at hq
    split_ifs at hq with hqk
    · have hzq : z q ∈ (F i).toSet :=
        ⟨hp.1.trans (EReal.coe_le_coe_iff.mpr (le_of_lt (hmono hpq))),
          (EReal.coe_le_coe_iff.mpr (hzmem q).2).trans hq.2⟩
      exact hne (hsep i p q hp hzq)
    · exact hne (hsep i p q hp hq)
  refine ⟨fun t => zFinal (t.cast hτeq), ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hpq; exact hzFinal_mono (by simpa using hpq)
  · intro t; exact hzFinal_mem _
  · intro i p q hp hq
    have := hzFinal_sep i (p.cast hτeq) (q.cast hτeq) hp hq
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · intro h0
    simp only [zFinal, Fin.cast_mk]
    have : ¬ (1 ≤ k ∧ (0 : ℕ) = k) := by omega
    rw [ite_eq_right this]
    exact hz0
  · intro h2
    have hk1 : 1 ≤ k := by omega
    simp only [zFinal, Fin.cast_mk]
    have hlast : (minCoverCount F (Set.Icc a b) - 1) = k := by omega
    rw [ite_eq_left ⟨hk1, hlast⟩]

/-- **Greedy Interval Witness Theorem on `ℝ` (`Set.univ`)** (§2).
Given a finite family `F` of closed intervals covering `ℝ`, there exist
`τ = minCoverCount F Set.univ` strictly increasing witnesses `z : Fin τ → ℝ`
such that no single interval `F i` contains two distinct witnesses. -/
theorem greedy_witnesses_univ {ι : Type*} [Fintype ι]
    (F : ι → ClosedInterval)
    (hcov : IsIntervalCover F Set.univ Finset.univ) :
    let τ := minCoverCount F Set.univ
    ∃ z : Fin τ → ℝ, StrictMono z ∧
      (∀ i (p q : Fin τ), z p ∈ (F i).toSet → z q ∈ (F i).toSet → p = q) := by
  classical
  let finLo : Finset ℝ :=
    (Finset.univ.filter fun i : ι => (F i).lo ≠ ⊥).image (fun i => (F i).lo.toReal)
  let finHi : Finset ℝ :=
    (Finset.univ.filter fun i : ι => (F i).hi ≠ ⊤).image (fun i => (F i).hi.toReal)
  let finPts0 : Finset ℝ := insert 0 (finLo ∪ finHi)
  let R : ℝ := finPts0.sup' (Finset.insert_nonempty 0 (finLo ∪ finHi)) (fun r => |r|) + 1
  have hR_pos : 0 < R := by
    have h0 : |(0 : ℝ)| ≤ finPts0.sup' (Finset.insert_nonempty 0 (finLo ∪ finHi)) (fun r => |r|) :=
      Finset.le_sup' (fun r : ℝ => |r|) (Finset.mem_insert_self 0 (finLo ∪ finHi))
    rw [abs_zero] at h0
    linarith
  have hlo_lt_R : ∀ i (r : ℝ), (F i).lo = (r : EReal) → -R < r ∧ r < R := by
    intro i r hr
    have hmem : r ∈ finPts0 := by
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hr]⟩, by simp [hr]⟩
    have hle : |r| ≤ finPts0.sup' (Finset.insert_nonempty 0 (finLo ∪ finHi)) (fun x => |x|) :=
      Finset.le_sup' (fun x : ℝ => |x|) hmem
    exact abs_lt.mp (by linarith)
  have hhi_lt_R : ∀ i (r : ℝ), (F i).hi = (r : EReal) → -R < r ∧ r < R := by
    intro i r hr
    have hmem : r ∈ finPts0 := by
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hr]⟩, by simp [hr]⟩
    have hle : |r| ≤ finPts0.sup' (Finset.insert_nonempty 0 (finLo ∪ finHi)) (fun x => |x|) :=
      Finset.le_sup' (fun x : ℝ => |x|) hmem
    exact abs_lt.mp (by linarith)
  have hcov_iff : ∀ T : Finset ι, IsIntervalCover F (Set.Icc (-R) R) T ↔ IsIntervalCover F Set.univ T := by
    intro T
    constructor
    · intro hT x _
      by_cases hxL : x < -R
      · have hneg := hT ⟨le_rfl, by linarith⟩
        simp only [Set.mem_iUnion, exists_prop] at hneg ⊢
        obtain ⟨i, hiT, himem⟩ := hneg
        refine ⟨i, hiT, ?_, (EReal.coe_le_coe_iff.mpr (le_of_lt hxL)).trans himem.2⟩
        cases hlo : (F i).lo with
        | bot => exact bot_le
        | top => exact absurd hlo (ne_of_lt (F i).lo_lt_top)
        | coe r =>
          have hlt := (hlo_lt_R i r hlo).1
          have hmem' := himem.1
          rw [hlo, EReal.coe_le_coe_iff] at hmem'
          linarith
      · push Not at hxL
        by_cases hxR : R < x
        · have hpos := hT ⟨by linarith, le_rfl⟩
          simp only [Set.mem_iUnion, exists_prop] at hpos ⊢
          obtain ⟨i, hiT, himem⟩ := hpos
          refine ⟨i, hiT, himem.1.trans (EReal.coe_le_coe_iff.mpr (le_of_lt hxR)), ?_⟩
          cases hhi : (F i).hi with
          | top => exact le_top
          | bot => exact absurd hhi (ne_of_gt (F i).bot_lt_hi)
          | coe r =>
            have hlt := (hhi_lt_R i r hhi).2
            have hmem' := himem.2
            rw [hhi, EReal.coe_le_coe_iff] at hmem'
            linarith
        · push Not at hxR
          exact hT ⟨hxL, hxR⟩
    · intro hT x _
      exact hT (Set.mem_univ x)
  have hcount_eq : minCoverCount F (Set.Icc (-R) R) = minCoverCount F Set.univ := by
    unfold minCoverCount
    congr 1; ext k
    simp only [Set.mem_ofPred_eq, hcov_iff]
  have hcovIcc : IsIntervalCover F (Set.Icc (-R) R) Finset.univ :=
    (hcov_iff Finset.univ).mpr hcov
  obtain ⟨z, hmono, _, hsep, _, _⟩ := greedy_witnesses_Icc F (by linarith : -R ≤ R) hcovIcc
  refine ⟨fun t => z (t.cast hcount_eq.symm), ?_, ?_⟩
  · intro p q hpq; exact hmono (by simpa using hpq)
  · intro i p q hp hq
    have := hsep i (p.cast hcount_eq.symm) (q.cast hcount_eq.symm) hp hq
    exact Fin.ext (by simpa using congrArg Fin.val this)

/-! ### Exact Multiset Counting (§2 & §5) -/

/-- Weakly increasing `n`-tuples from `Fin τ` (representing multisets of size `n`). -/
abbrev MonoWord (n τ : ℕ) := { w : Fin n → Fin τ // Monotone w }

/-- Stars-and-bars bijection: `MonoWord n τ ≃ { s : Finset (Fin (n + τ - 1)) // s.card = n }`
for `τ ≥ 1`, sending `w` to `{ w i + i | i : Fin n }`. -/
private lemma strictMono_fin_gap {n m : ℕ} {e : Fin n ↪o Fin m} {a b : Fin n} (hab : a ≤ b) :
    (e a).1 + (b.1 - a.1) ≤ (e b).1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have hba : b = a := Fin.ext (by omega)
    subst hba; simp
  | succ d ih =>
    have hbprev : a.1 + d < n := by have := b.2; omega
    let b' : Fin n := ⟨a.1 + d, hbprev⟩
    have hab' : a ≤ b' := Fin.mk_le_mk.mpr (by omega)
    have hb'lt : b' < b := Fin.mk_lt_mk.mpr (by omega)
    have h1 := ih (b := b') hab' rfl
    have h2 : (e b').1 < (e b).1 := e.strictMono hb'lt
    have hb'val : b'.1 = a.1 + d := rfl
    omega

noncomputable def monoWordEquivPowersetCard (n τ : ℕ) (hτ : 1 ≤ τ) :
    MonoWord n τ ≃ Finset.powersetCard n (Finset.univ : Finset (Fin (n + τ - 1))) where
  toFun w :=
    let f : Fin n → Fin (n + τ - 1) := fun i => ⟨(w.1 i).1 + i.1, by
      have hw := (w.1 i).2; have hi := i.2; omega⟩
    have hf : StrictMono f := fun i j hij => by
      have hwij : (w.1 i).1 ≤ (w.1 j).1 := w.2 (le_of_lt hij)
      exact Fin.mk_lt_mk.mpr (by omega)
    ⟨Finset.univ.image f, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]⟩⟩
  invFun s :=
    let hcard : s.1.card = n := (Finset.mem_powersetCard.mp s.2).2
    let e := s.1.orderEmbOfFin hcard
    ⟨fun i => ⟨(e i).1 - i.1, by
      have hn1 : n - 1 < n := by have := i.2; omega
      have hlast : i ≤ ⟨n - 1, hn1⟩ := Fin.mk_le_mk.mpr (by have := i.2; omega)
      have h1 := strictMono_fin_gap (e := e) hlast
      have h2 : (e ⟨n - 1, hn1⟩).1 < n + τ - 1 := (e ⟨n - 1, hn1⟩).2
      have h3 : (⟨n - 1, hn1⟩ : Fin n).1 = n - 1 := rfl
      have hi := i.2
      omega⟩,
    fun i j hij => by
      have h1 := strictMono_fin_gap (e := e) hij
      have hij' : i.1 ≤ j.1 := hij
      exact Fin.mk_le_mk.mpr (by omega)⟩
  left_inv w := by
    apply Subtype.ext; funext i; apply Fin.ext
    let f : Fin n → Fin (n + τ - 1) := fun k => ⟨(w.1 k).1 + k.1, by
      have hw := (w.1 k).2; have hk := k.2; omega⟩
    have hf : StrictMono f := fun a b hab => by
      have hwab : (w.1 a).1 ≤ (w.1 b).1 := w.2 (le_of_lt hab)
      exact Fin.mk_lt_mk.mpr (by omega)
    let fEmb : Fin n ↪o Fin (n + τ - 1) := OrderEmbedding.ofStrictMono f hf
    have hcard : (Finset.univ.image f).card = n := by
      rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
    have hrange : Set.range fEmb = (Finset.univ.image f : Set (Fin (n + τ - 1))) := by
      ext x; simp [fEmb, f]
    have heq : fEmb = (Finset.univ.image f).orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique' hcard (f := fEmb) fun k =>
        Finset.mem_image_of_mem f (Finset.mem_univ k)
    change ((Finset.univ.image f).orderEmbOfFin hcard i).1 - i.1 = (w.1 i).1
    rw [← heq]
    change ((w.1 i).1 + i.1) - i.1 = (w.1 i).1
    omega
  right_inv s := by
    refine Subtype.ext (Finset.ext fun x => ?_)
    let hcard : s.1.card = n := (Finset.mem_powersetCard.mp s.2).2
    let e := s.1.orderEmbOfFin hcard
    have he_ge : ∀ i : Fin n, i.1 ≤ (e i).1 := by
      intro i
      have h0 : (⟨0, Nat.pos_of_ne_zero (by have := i.2; omega)⟩ : Fin n) ≤ i :=
        Fin.mk_le_mk.mpr (Nat.zero_le _)
      have h1 := strictMono_fin_gap (e := e) h0
      have h0val : (⟨0, Nat.pos_of_ne_zero (by have := i.2; omega)⟩ : Fin n).1 = 0 := rfl
      omega
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have hval : (⟨(e i).1 - i.1 + i.1, by have := (e i).2; omega⟩ : Fin (n + τ - 1)) = e i :=
        Fin.ext (Nat.sub_add_cancel (he_ge i))
      rw [hval]
      exact Finset.orderEmbOfFin_mem s.1 hcard i
    · intro hx
      have hrange : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := hrange
      refine ⟨i, Fin.ext (Nat.sub_add_cancel (he_ge i))⟩

/-- **Exact Multiset Count (§2, Eq. (1))**:
`|{ w : Fin n → Fin τ | Monotone w }| = Nat.choose (n + τ - 1) n` for `τ ≥ 1`. -/
theorem card_monoWord (n τ : ℕ) (hτ : 1 ≤ τ) :
    Nat.card (MonoWord n τ) = Nat.choose (n + τ - 1) n := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (monoWordEquivPowersetCard n τ hτ),
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

/-- Monotone words touching at least one of the two endpoints `0` or `τ - 1` (§5, sphere). -/
abbrev SphereMonoWord (n τ : ℕ) (hτ : 1 ≤ τ) :=
  { w : MonoWord n τ // (∃ i, w.1 i = ⟨0, hτ⟩) ∨ (∃ i, w.1 i = ⟨τ - 1, by omega⟩) }

/-- **Sphere Multiset Count (§5, Eq. (5))**:
For `τ ≥ 2`, the number of monotone `n`-tuples from `Fin τ` containing `0` or `τ - 1` is
`Nat.choose (n + τ - 1) n - Nat.choose (n + τ - 3) n`. -/
theorem card_sphereMonoWord (n τ : ℕ) (hτ : 2 ≤ τ) :
    Nat.card (SphereMonoWord n τ (by omega)) =
      Nat.choose (n + τ - 1) n - Nat.choose (n + τ - 3) n := by
  classical
  let p : MonoWord n τ → Prop :=
    fun w => (∃ i, w.1 i = ⟨0, by omega⟩) ∨ (∃ i, w.1 i = ⟨τ - 1, by omega⟩)
  rw [Nat.card_eq_fintype_card]
  have hsplit := Fintype.card_subtype_compl p
  have hcomp : Fintype.card { w : MonoWord n τ // ¬ p w } = Nat.choose (n + τ - 3) n := by
    by_cases hτ2 : τ = 2
    · subst hτ2
      by_cases hn : n = 0
      · subst hn
        let _ : Unique { w : MonoWord 0 2 // ¬ p w } :=
          ⟨⟨⟨⟨Fin.elim0, fun i => i.elim0⟩, by simp [p]⟩⟩,
            fun x => Subtype.ext (Subtype.ext (funext fun i => i.elim0))⟩
        rw [Fintype.card_unique]
        simp
      · have : IsEmpty { w : MonoWord n 2 // ¬ p w } := ⟨fun ⟨w, hw⟩ => by
          have hval := (w.1 ⟨0, Nat.pos_of_ne_zero hn⟩).2
          have h01 : (w.1 ⟨0, Nat.pos_of_ne_zero hn⟩).1 = 0 ∨
              (w.1 ⟨0, Nat.pos_of_ne_zero hn⟩).1 = 1 := by omega
          rcases h01 with h0 | h1
          · exact hw (Or.inl ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Fin.ext h0⟩)
          · exact hw (Or.inr ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Fin.ext h1⟩)⟩
        rw [Fintype.card_eq_zero]
        have hlt : n + 2 - 3 < n := by omega
        exact (Nat.choose_eq_zero_of_lt hlt).symm
    · have hτ3 : 1 ≤ τ - 2 := by omega
      let e : { w : MonoWord n τ // ¬ p w } ≃ MonoWord n (τ - 2) :=
        { toFun := fun ⟨w, hw⟩ =>
            ⟨fun i => ⟨(w.1 i).1 - 1, by
              have hne0 : (w.1 i).1 ≠ 0 := fun h => hw (Or.inl ⟨i, Fin.ext h⟩)
              have hne1 : (w.1 i).1 ≠ τ - 1 := fun h => hw (Or.inr ⟨i, Fin.ext h⟩)
              have hlt := (w.1 i).2
              omega⟩,
            fun i j hij => Nat.sub_le_sub_right (w.2 hij) 1⟩
          invFun := fun u =>
            ⟨⟨fun i => ⟨(u.1 i).1 + 1, by have := (u.1 i).2; omega⟩,
              fun i j hij => Nat.add_le_add_right (u.2 hij) 1⟩,
              by
                rintro (⟨i, hi⟩ | ⟨i, hi⟩)
                · have h0 : (u.1 i).1 + 1 = 0 := congrArg Fin.val hi
                  omega
                · have h1 : (u.1 i).1 + 1 = τ - 1 := congrArg Fin.val hi
                  have hlt : (u.1 i).1 < τ - 2 := (u.1 i).2
                  omega⟩
          left_inv := fun ⟨w, hw⟩ => by
            apply Subtype.ext; apply Subtype.ext; funext i; apply Fin.ext
            have hne0 : (w.1 i).1 ≠ 0 := fun h => hw (Or.inl ⟨i, Fin.ext h⟩)
            dsimp; omega
          right_inv := fun u => by
            apply Subtype.ext; funext i; apply Fin.ext
            dsimp }
      rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card, card_monoWord n (τ - 2) hτ3]
      have h : n + (τ - 2) - 1 = n + τ - 3 := by omega
      rw [h]
  have htot : Fintype.card (MonoWord n τ) = Nat.choose (n + τ - 1) n := by
    rw [← Nat.card_eq_fintype_card]
    exact card_monoWord n τ (by omega)
  have hle_tot : Fintype.card { w : MonoWord n τ // p w } ≤ Fintype.card (MonoWord n τ) :=
    Fintype.card_subtype_le p
  change Fintype.card { w : MonoWord n τ // p w } = _
  omega

/-- **Sorting Enlargement Lemma (§2)**:
If a family of closed intervals `I : Fin m → ClosedInterval` has monotone left and right endpoints,
and `lam : Fin n → ℝ` is monotone with `∀ k, lam k ∈ (I (w k)).toSet`, then sorting the word `w`
into a monotone word `w'` preserves `∀ k, lam k ∈ (I (w'.1 k)).toSet`. -/
theorem mem_sorted_word_of_monotone_intervals {n m : ℕ}
    (I : Fin m → ClosedInterval)
    (hlo : Monotone fun j => (I j).lo) (hhi : Monotone fun j => (I j).hi)
    {lam : Fin n → ℝ} (hlam : Monotone lam)
    {w : Fin n → Fin m} (hw : ∀ k, lam k ∈ (I (w k)).toSet) :
    ∃ w' : MonoWord n m, ∀ k, lam k ∈ (I (w'.1 k)).toSet := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort w
  let w' : Fin n → Fin m := w ∘ σ
  have hw'_mono : Monotone w' := Tuple.monotone_sort w
  refine ⟨⟨w', hw'_mono⟩, fun k => ?_⟩
  constructor
  · have hex : ∃ a : Fin n, a ≤ k ∧ w' k ≤ w a := by
      by_contra hall
      push Not at hall
      let S : Finset (Fin n) := Finset.univ.filter (· ≤ k)
      let T : Finset (Fin n) := Finset.univ.filter (· < k)
      have hsub : S.image σ.symm ⊆ T := by
        intro j hj
        obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hj
        have ha : a ≤ k := (Finset.mem_filter.mp haS).2
        have hlt : w a < w' k := hall a ha
        have hjlt : σ.symm a < k := by
          by_contra hge
          push Not at hge
          have : w' k ≤ w' (σ.symm a) := hw'_mono hge
          simp only [w', Function.comp_apply, Equiv.apply_symm_apply] at this
          exact not_lt_of_ge this hlt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ σ.symm.injective] at hcard_le
      have hScard : S.card = k.1 + 1 := by
        have : S = Finset.Iic k := by ext x; simp [S]
        rw [this, Fin.card_Iic]
      have hTcard : T.card = k.1 := by
        have : T = Finset.Iio k := by ext x; simp [T]
        rw [this, Fin.card_Iio]
      omega
    obtain ⟨a, hak, hwa⟩ := hex
    exact (hlo hwa).trans ((hw a).1.trans (EReal.coe_le_coe_iff.mpr (hlam hak)))
  · have hex : ∃ b : Fin n, k ≤ b ∧ w b ≤ w' k := by
      by_contra hall
      push Not at hall
      let S : Finset (Fin n) := Finset.univ.filter (k ≤ ·)
      let T : Finset (Fin n) := Finset.univ.filter (k < ·)
      have hsub : S.image σ.symm ⊆ T := by
        intro j hj
        obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hj
        have hb : k ≤ b := (Finset.mem_filter.mp hbS).2
        have hlt : w' k < w b := hall b hb
        have hjgt : k < σ.symm b := by
          by_contra hle
          push Not at hle
          have : w' (σ.symm b) ≤ w' k := hw'_mono hle
          simp only [w', Function.comp_apply, Equiv.apply_symm_apply] at this
          exact not_lt_of_ge this hlt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjgt⟩
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ σ.symm.injective] at hcard_le
      have hScard : S.card = n - k.1 := by
        have : S = Finset.Ici k := by ext x; simp [S]
        rw [this, Fin.card_Ici]
      have hTcard : T.card = n - 1 - k.1 := by
        have : T = Finset.Ioi k := by ext x; simp [T]
        rw [this, Fin.card_Ioi]
      have hk := k.2
      omega
    obtain ⟨b, hkb, hwb⟩ := hex
    exact ((EReal.coe_le_coe_iff.mpr (hlam hkb)).trans (hw b).2).trans (hhi hwb)

/-- **Block Composition Ball Count (§5)**:
For independent matrix blocks of sizes `n b` and cover numbers `τ b ≥ 1`,
the number of block-monotone word tuples is `∏ b, Nat.choose (n b + τ b - 1) (n b)`. -/
theorem card_block_monoWords {B : Type*} [Fintype B]
    (n τ : B → ℕ) (hτ : ∀ b, 1 ≤ τ b) :
    Nat.card (∀ b : B, MonoWord (n b) (τ b)) =
      ∏ b : B, Nat.choose (n b + τ b - 1) (n b) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  refine Finset.prod_congr rfl fun b _ => by
    rw [← Nat.card_eq_fintype_card]
    exact card_monoWord (n b) (τ b) (hτ b)

/-- **Comparison with `n` independent scalar channels (§5)**:
`n` scalar channels require `τ ^ n` strategies, while one Hermitian block of order `n`
requires `Nat.choose (n + τ - 1) n ≤ τ ^ n`. -/
theorem card_monoWord_le_pow (n τ : ℕ) (hτ : 1 ≤ τ) :
    Nat.choose (n + τ - 1) n ≤ τ ^ n := by
  classical
  rw [← card_monoWord n τ hτ, Nat.card_eq_fintype_card]
  calc Fintype.card (MonoWord n τ)
      ≤ Fintype.card (Fin n → Fin τ) := Fintype.card_subtype_le _
    _ = τ ^ n := by simp

end StructureCompetition.MatrixPolynomial
