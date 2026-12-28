import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Rational node data. R is the space of relations among the vanishing
cycles. The affine translation is represented by a modulo R-perp.
This file proves statements of linear algebra, not the geometric
identifications or the existence of the required singular section.
-/

namespace SignedLoop

set_option autoImplicit false
open Finset
variable {ι : Type} [Fintype ι]
abbrev Vec (ι : Type) := ι → ℚ

def pairing (x y : Vec ι) : ℚ := ∑ i, x i * y i
def Hidden (R : Submodule ℚ (Vec ι)) (a : Vec ι) : Prop :=
  ∀ r, r ∈ R → pairing r a = 0
def D (m a : Vec ι) : Vec ι := fun i => m i * a i
def Detect (R : Submodule ℚ (Vec ι)) (a m : Vec ι) : Prop :=
  ∀ y, Hidden R y → D m (a - y) ∉ R
def Balanced (R : Submodule ℚ (Vec ι)) (m : Vec ι) : Prop :=
  (∀ i, m i * m i = 1) ∧ ∀ r ∈ R, Hidden R (D m r)

theorem detect_not_hidden (R : Submodule ℚ (Vec ι)) (a m : Vec ι)
    (h : Detect R a m) : ¬ Hidden R a := by
  intro ha
  apply h a ha
  have hz : D m (a - a) = 0 := by ext i; simp [D]
  rw [hz]
  exact R.zero_mem

theorem balanced_exact (R : Submodule ℚ (Vec ι)) (a m : Vec ι)
    (h : Balanced R m) : Detect R a m ↔ ¬ Hidden R a := by
  refine ⟨detect_not_hidden R a m, ?_⟩
  intro ha y hy hz
  apply ha
  have s := h.2 _ hz
  have e : D m (D m (a - y)) = a - y := by
    ext i
    simp only [D, ← mul_assoc, h.1, one_mul]
  rw [e] at s
  intro r hr
  have h0 := s r hr
  simp only [pairing, Pi.sub_apply, mul_sub, sum_sub_distrib] at h0
  exact (sub_eq_zero.mp h0).trans (hy r hr)

/-- Conversely, a sign pattern that works for all affine classes is balanced. -/
theorem full_detection_iff (R : Submodule ℚ (Vec ι)) (m : Vec ι)
    (hm : ∀ i, m i * m i = 1) :
    (∀ a, Detect R a m ↔ ¬ Hidden R a) ↔ Balanced R m := by
  refine ⟨?_, fun hb a => balanced_exact R a m hb⟩
  intro h
  refine ⟨hm, ?_⟩
  intro r hr
  by_contra hn
  apply (h (D m r)).mpr hn 0 (by intro x _; simp [pairing])
  have e : D m (D m r - 0) = r := by
    rw [sub_zero]
    ext i
    simp only [D, ← mul_assoc, hm, one_mul]
  rwa [e]

private theorem avoid (R : Submodule ℚ (Vec ι))
    (hg : ∀ i, ∃ v, Hidden R v ∧ v i ≠ 0) (s : Finset ι) :
    ∃ w, Hidden R w ∧ ∀ i ∈ s, w i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by intro r _; simp [pairing], by simp⟩
  | @insert i s _ ih =>
    obtain ⟨u, hu, hne⟩ := ih
    obtain ⟨v, hv, hi⟩ := hg i
    obtain ⟨c, hc⟩ := (univ.image (fun j => -u j / v j)).exists_notMem
    refine ⟨(fun j => u j + c * v j), ?_, ?_⟩
    · intro r hr
      have e : pairing r (fun j => u j + c * v j) = pairing r u + c * pairing r v := by
        simp only [pairing, mul_add, sum_add_distrib, mul_sum]
        apply congrArg ((∑ i, r i * u i) + ·)
        exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      rw [e, hu r hr, hv r hr, mul_zero, add_zero]
    · intro j hj z
      by_cases hjv : v j = 0
      · rcases mem_insert.mp hj with rfl | hjs
        · exact hi hjv
        · exact hne j hjs (by simpa [hjv] using z)
      · apply hc
        apply mem_image.mpr
        exact ⟨j, mem_univ _, (div_eq_iff hjv).mpr (by linarith)⟩

private lemma integral_scale (q : Vec ι) :
    ∃ (m : ι → ℤ) (c : ℚ), c ≠ 0 ∧ ∀ i, (m i : ℚ) = c * q i := by
  classical
  let n : ι → ℕ := fun i => (q i).den
  refine ⟨fun i => (↑(∏ j ∈ univ.erase i, n j) : ℤ) * (q i).num,
          ↑(∏ j, n j), ?_, ?_⟩
  · have h : (∏ j, n j) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun i _ => (q i).den_pos.ne')
    exact_mod_cast h
  · intro i
    rw [Int.cast_mul, Int.cast_natCast, ← prod_erase_mul _ n (mem_univ i), Nat.cast_mul,
      mul_assoc, show (↑(n i) : ℚ) * q i = _ from (q i).den_mul_eq_num]

/-- A prescribed nonzero obstruction relation yields a single integral
winding vector with precisely the same support. -/
theorem signed_witness (R : Submodule ℚ (Vec ι)) (a r : Vec ι)
    (hr : r ∈ R) (h : pairing r a ≠ 0)
    (hg : ∀ i, ∃ v, Hidden R v ∧ v i ≠ 0) :
    ∃ m : ι → ℤ, (∀ i, m i = 0 ↔ r i = 0) ∧ Detect R a (fun i => (m i : ℚ)) := by
  obtain ⟨w,hw,hne⟩ := avoid R hg univ
  have hw' (i : ι) := hne i (mem_univ i)
  obtain ⟨m,c,hc,hm⟩ := integral_scale (fun i => r i / w i)
  refine ⟨m, ?_, ?_⟩
  · intro i
    have hi : (m i : ℚ) = c * (r i / w i) := hm i
    rw [← Int.cast_eq_zero (α := ℚ), hi, mul_eq_zero, div_eq_zero_iff]
    simp [hc, hw' i]
  · intro y hy hz
    have z := hw _ hz
    have e : pairing (D (fun i => (m i : ℚ)) (a-y)) w =
        c * (pairing r a - pairing r y) := by
      simp only [pairing, D, Pi.sub_apply, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl ?_
      intro i _
      rw [hm]
      have e0 := hw' i
      field_simp
    rw [e, hy r hr, sub_zero] at z
    exact (mul_ne_zero hc h) z

theorem one_loop_iff (R : Submodule ℚ (Vec ι)) (a : Vec ι)
    (hg : ∀ i, ∃ v, Hidden R v ∧ v i ≠ 0) :
    (∃ m : ι → ℤ, Detect R a (fun i => (m i : ℚ))) ↔ ¬ Hidden R a := by
  constructor
  · rintro ⟨m, hm⟩
    exact detect_not_hidden R a _ hm
  · intro h
    unfold Hidden at h
    push Not at h
    obtain ⟨r,hr,hra⟩ := h
    obtain ⟨m,_,hd⟩ := signed_witness R a r hr hra hg
    exact ⟨m,hd⟩

/-- If R has a single full-support signed generator, a loop omitting a
coordinate always loses the obstruction. -/
theorem missing_slot (r a m : Vec ι) (i : ι) (hi : r i ≠ 0) (hm : m i = 0) :
    ¬ Detect (Submodule.span ℚ {r}) a m := by
  classical
  let y : Vec ι := fun j => a j - (if j = i then pairing r a / r i else 0)
  intro hd
  apply hd y
  · intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have e : pairing (c • r) y = c * pairing r y := by
      simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]
    rw [e]
    suffices pairing r y = 0 by rw [this, mul_zero]
    have f : pairing r y = pairing r a - r i * (pairing r a / r i) := by
      simp [pairing, y, mul_sub, sum_sub_distrib, mul_ite]
    rw [f, mul_div_cancel₀ _ hi, sub_self]
  · have e : D m (a - y) = 0 := by
      funext j
      by_cases hj : j = i
      · simp [D, hj, hm]
      · simp [D, y, hj]
    rw [e]
    exact Submodule.zero_mem _

private lemma perp_line (r y : Vec ι) :
    Hidden (Submodule.span ℚ {r}) y ↔ pairing r y = 0 := by
  refine ⟨fun h => h r (Submodule.mem_span_singleton_self r), ?_⟩
  intro h x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have e : pairing (c • r) y = c * pairing r y := by
    simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]
  rw [e, h, mul_zero]

/-- The local rank-one test including arbitrary missing meridians. -/
theorem line_test (r a m : Vec ι) (hr : ∀ i, r i ≠ 0)
    (ha : pairing r a ≠ 0) :
    Detect (Submodule.span ℚ {r}) a m ↔
      (∀ i, m i ≠ 0) ∧ (∑ i, r i * r i / m i) = 0 := by
  let f : Vec ι := fun i => r i / m i
  have fe : pairing r f = ∑ i, r i * r i / m i := by
    simp only [pairing, f, mul_div_assoc]
  constructor
  · intro hd
    have hm : ∀ i, m i ≠ 0 := fun i hi => missing_slot r a m i (hr i) hi hd
    refine ⟨hm, ?_⟩
    rw [← fe]
    by_contra hf
    let c := pairing r a / pairing r f
    let y : Vec ι := fun j => a j - c * f j
    apply hd y
    · rw [perp_line]
      have e : pairing r y = pairing r a - c * pairing r f := by
        simp only [pairing, y, mul_sub, sum_sub_distrib, mul_sum]
        congr 1
        exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      rw [e, show c * pairing r f = pairing r a from div_mul_cancel₀ _ hf, sub_self]
    · apply Submodule.mem_span_singleton.mpr
      refine ⟨c, ?_⟩
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, D, Pi.sub_apply, y, f, sub_sub_cancel]
      rw [mul_left_comm, mul_div_cancel₀ _ (hm i)]
  · rintro ⟨hm,hf⟩ y hy hmem
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hmem
    have e : pairing r a - pairing r y = c * pairing r f := by
      simp only [pairing, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl ?_
      intro i _
      have hci := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul, D, Pi.sub_apply] at hci
      change r i * a i - r i * y i = c * (r i * (r i / m i))
      have hmi := hm i
      field_simp
      linear_combination -r i * hci
    rw [(perp_line r y).mp hy, fe, hf, mul_zero, sub_zero] at e
    exact ha e

/-- One relation with coefficients ±1. -/
theorem reciprocal_test (r a m : Vec ι) (hr : ∀ i, r i * r i = 1)
    (ha : pairing r a ≠ 0) :
    Detect (Submodule.span ℚ {r}) a m ↔
      (∀ i, m i ≠ 0) ∧ (∑ i, (m i)⁻¹) = 0 := by
  have ht (i : ι) : r i ≠ 0 := by
    intro e
    have h := hr i
    rw [e, zero_mul] at h
    exact zero_ne_one h
  rw [line_test r a m ht ha]
  simp only [hr, one_div]

/-- A relation is read by this loop exactly when it is a diagonal
multiple of a vector annihilating all relations and is itself a relation. -/
def Visible (R : Submodule ℚ (Vec ι)) (m r : Vec ι) : Prop :=
  r ∈ R ∧ ∃ w, Hidden R w ∧ D m w = r

theorem no_common_reader (R : Submodule ℚ (Vec ι)) (m r s : Vec ι)
    (i : ι) (hri : r i ≠ 0) (hsi : s i ≠ 0)
    (hoverlap : ∀ j, j ≠ i → r j = 0 ∨ s j = 0) :
    ¬ (Visible R m r ∧ Visible R m s) := by
  classical
  rintro ⟨⟨hr, u, _, hru⟩, ⟨_, v, hv, hsv⟩⟩
  have z := hv r hr
  have ui : v i ≠ 0 := by
    intro h
    exact hsi (by rw [← hsv]; simp [D, h])
  -- v may be nonzero outside supp(m). Use u and v through the same diagonal.
  unfold pairing at z
  rw [sum_eq_single i] at z
  · exact mul_ne_zero hri ui z
  · intro j _ hji
    rcases hoverlap j hji with hj | hj
    · rw [hj, zero_mul]
    · have e : r j * v j = u j * s j := by
        rw [← hru, ← hsv]
        simp only [D]
        ring
      rw [e, hj, mul_zero]
  · simp

theorem visible_integer (R : Submodule ℚ (Vec ι)) (r : Vec ι) (hr : r ∈ R)
    (hg : ∀ i, ∃ v, Hidden R v ∧ v i ≠ 0) :
    ∃ m : ι → ℤ, (∀ i, m i = 0 ↔ r i = 0) ∧
      Visible R (fun i => (m i : ℚ)) r := by
  obtain ⟨w,hw,hne⟩ := avoid R hg univ
  have hw' (i : ι) := hne i (mem_univ i)
  obtain ⟨m,c,hc,hm⟩ := integral_scale (fun i => r i / w i)
  refine ⟨m, ?_, hr, fun j => w j / c, ?_, ?_⟩
  · intro i
    have hi : (m i : ℚ) = c * (r i / w i) := hm i
    rw [← Int.cast_eq_zero (α := ℚ), hi, mul_eq_zero, div_eq_zero_iff]
    simp [hc, hw' i]
  · intro y hy
    have e : pairing y (fun j => w j / c) = pairing y w / c := by
      simp only [pairing, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    rw [e, hw y hy, zero_div]
  · funext i
    simp only [D, hm]
    have hn := hw' i
    field_simp

theorem positive_blind (R : Submodule ℚ (Vec ι)) (m r : Vec ι)
    (hm : ∀ i, 0 ≤ m i) (h : Visible R m r) : r = 0 := by
  obtain ⟨hr,w,hw,rfl⟩ := h
  have e := hw _ hr
  have ha (i : ι) (_ : i ∈ univ) : 0 ≤ m i * w i * w i := by
    rw [mul_assoc]
    exact mul_nonneg (hm i) (mul_self_nonneg _)
  have z := (sum_eq_zero_iff_of_nonneg ha).mp e
  funext i
  rcases mul_eq_zero.mp (z i (mem_univ i)) with hh | hh
  · exact hh
  · simp [D, hh]

private lemma separates {R : Submodule ℚ (Vec ι)} {x : Vec ι} (hx : x ∉ R) :
    ∃ w, Hidden R w ∧ pairing x w ≠ 0 := by
  classical
  obtain ⟨f,hf,hR⟩ := Submodule.exists_le_ker_of_notMem hx
  let w : Vec ι := fun i => f (Pi.single i 1)
  have e (v : Vec ι) : f v = pairing v w := by
    calc
      f v = f (∑ i, v i • (Pi.single i 1 : Vec ι)) := by
        congr 1
        simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using
          (Finset.univ_sum_single v).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, pairing, w]
  refine ⟨w, ?_, by rwa [← e]⟩
  intro y hy
  rw [← e]
  exact LinearMap.mem_ker.mp (hR hy)

private def orthSpace (R : Submodule ℚ (Vec ι)) : Submodule ℚ (Vec ι) where
  carrier := {x | Hidden R x}
  zero_mem' := by intro y _; simp [pairing]
  add_mem' := by
    intro x y hx hy z hz
    have e : pairing z (x+y) = pairing z x + pairing z y := by
      simp only [pairing, Pi.add_apply, mul_add, sum_add_distrib]
    rw [e, hx z hz, hy z hz, add_zero]
  smul_mem' := by
    intro c x hx z hz
    have e : pairing z (c • x) = c * pairing z x := by
      simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [e, hx z hz, mul_zero]

private def diag (m : Vec ι) : Vec ι →ₗ[ℚ] Vec ι where
  toFun := D m
  map_add' x y := by ext i; simp [D, mul_add]
  map_smul' c x := by
    ext i
    simp only [D, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    exact mul_left_comm _ _ _

private lemma diag_pair (m x y : Vec ι) : pairing (D m x) y = pairing (D m y) x := by
  unfold pairing D
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

/-- This equality of tests retains the actual support, including zero windings. -/
theorem detect_iff_visible (R : Submodule ℚ (Vec ι)) (m a : Vec ι) :
    Detect R a m ↔ ∃ r, Visible R m r ∧ pairing r a ≠ 0 := by
  constructor
  · intro h
    let U := R ⊔ (orthSpace R).map (diag m)
    have hU : D m a ∉ U := by
      intro hu
      obtain ⟨r, hr, v, hv, he⟩ := Submodule.mem_sup.mp hu
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hv
      apply h y hy
      change diag m (a-y) ∈ R
      rw [map_sub]
      change r + diag m y = diag m a at he
      rwa [← he, add_sub_cancel_right]
    obtain ⟨w,hw,hx⟩ := separates hU
    have ho : Hidden R w := fun r hr => hw r (Submodule.mem_sup_left hr)
    refine ⟨D m w, ⟨?_, w, ho, rfl⟩, ?_⟩
    · by_contra hn
      obtain ⟨y,hy,hnz⟩ := separates hn
      apply hnz
      rw [diag_pair]
      exact hw _ (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨y,hy,rfl⟩))
    · rwa [diag_pair]
  · rintro ⟨_, ⟨hr,w,hw,rfl⟩, hn⟩ y hy he
    have z := hw _ he
    rw [diag_pair] at z
    have e : pairing (D m w) (a-y) = pairing (D m w) a - pairing (D m w) y := by
      simp only [pairing, Pi.sub_apply, mul_sub, sum_sub_distrib]
    rw [e, hy _ hr, sub_zero] at z
    exact hn z

theorem support_test (R : Submodule ℚ (Vec ι)) (a : Vec ι) (S : Set ι)
    (hg : ∀ i, ∃ v, Hidden R v ∧ v i ≠ 0) :
    (∃ m : ι → ℤ, (∀ i ∉ S, m i = 0) ∧ Detect R a (fun i => (m i : ℚ))) ↔
      ∃ r ∈ R, (∀ i ∉ S, r i = 0) ∧ pairing r a ≠ 0 := by
  constructor
  · rintro ⟨m, hm, hd⟩
    obtain ⟨_,⟨hr,w,_,rfl⟩,h⟩ := (detect_iff_visible R _ a).mp hd
    refine ⟨_,hr,?_,h⟩
    intro i hi
    simp [D, hm i hi]
  · rintro ⟨r,hr,hs,hn⟩
    obtain ⟨m,hm,hd⟩ := signed_witness R a r hr hn hg
    exact ⟨m, fun i hi => (hm i).mpr (hs i hi), hd⟩

theorem one_sided_invisible (R : Submodule ℚ (Vec ι)) (a m : Vec ι)
    (hm : ∀ i, 0 ≤ m i) : ¬ Detect R a m := by
  intro hd
  obtain ⟨r,hr,hn⟩ := (detect_iff_visible R m a).mp hd
  have z := positive_blind R m r hm hr
  exact hn (by simp [pairing, z])
end SignedLoop
