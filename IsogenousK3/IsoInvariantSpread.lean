import IsoInvariantWords
import Mathlib.Data.Finset.Max

namespace IsoInvariant

open Finset
open scoped Classical

variable {K I : Type*} [Field K] [Fintype I]

@[simp] theorem mem_fiber {w : I → Label} {a : Axis} {i : I} :
    i ∈ fiber w a ↔ w i = some a := by simp [fiber]

noncomputable def paint (w : I → Label) (s : Finset I) (b : Axis) : I → Label :=
  fun i => if i ∈ s then some b else w i

theorem palette_grows {w : I → Label} {a b : Axis} (hb : ∀ i, w i ≠ some b)
    {s : Finset I} (hs : s ⊂ fiber w a) (hne : s.Nonempty) :
    palette w ⊂ palette (paint w s b) := by
  obtain ⟨j, hj, hj'⟩ := exists_of_ssubset hs
  obtain ⟨k, hk⟩ := hne
  constructor
  · intro l hl
    obtain ⟨i, _, rfl⟩ := mem_image.mp hl
    apply mem_image.mpr
    by_cases hi : i ∈ s
    · exact ⟨j, mem_univ _, by rw [paint, ite_eq_right hj', mem_fiber.mp hj,
        mem_fiber.mp (hs.1 hi)]⟩
    exact ⟨i, mem_univ _, by rw [paint, ite_eq_right hi]⟩
  intro bad
  have hm : some b ∈ palette (paint w s b) :=
    mem_image.mpr ⟨k, mem_univ _, by rw [paint, ite_eq_left hk]⟩
  obtain ⟨i, _, hi⟩ := mem_image.mp (bad hm)
  exact hb i hi

theorem paint_all {w : I → Label} {a b : Axis} (hb : ∀ i, w i ≠ some b) :
    paint w (fiber w a) b = recolor (Equiv.swap a b) w := by
  funext i
  simp only [paint, mem_fiber, recolor]
  have hi := hb i
  cases h : w i with
  | none => simp
  | some j =>
    by_cases he : j = a
    · subst j
      simp
    have hj : j ≠ b := fun h' => hi (h.trans (congrArg some h'))
    simp [he, Equiv.swap_apply_of_ne_of_ne he hj]

noncomputable def scaleOn (s : Finset I) (r : K) (w : I → Label) : I → X K :=
  fun i => (if i ∈ s then r else 1) • vec K (w i)

theorem scale_coeff (F : Form K I) (s : Finset I) (r : K) (w : I → Label) :
    F (scaleOn s r w) = r ^ s.card * coeff F w := by
  unfold scaleOn
  rw [F.map_smul_univ]
  simp only [RingHom.id_apply, smul_eq_mul, coeff]
  rw [← prod_filter (s := univ) (fun i => i ∈ s) (fun _ => r)]
  simp

theorem mixed_zero (F : Form K I) (w : I → Label) (s t : Finset I) (b : Axis)
    (r q : K) (hz : coeff F (paint w s b) = 0) :
    F (s.piecewise (fun _ => q • vec K (some b)) (scaleOn t r w)) = 0 := by
  let c : I → K := fun i => if i ∈ s then q else if i ∈ t then r else 1
  have he : s.piecewise (fun _ => q • vec K (some b)) (scaleOn t r w) =
      fun i => c i • vec K (paint w s b i) := by
    funext i
    by_cases hi : i ∈ s <;> simp [piecewise, scaleOn, paint, c, hi]
  rw [he, F.map_smul_univ]
  exact smul_eq_zero_of_right _ hz

theorem spread_sum [CharZero K] {F : Form K I} (h : SOFixed F) (w : I → Label)
    {a b : Axis} (hab : a ≠ b) (hb : ∀ i, w i ≠ some b) :
    coeff F w = ∑ s ∈ (fiber w a).powerset,
      F (s.piecewise (fun _ => (4 / 5 : K) • vec K (some b))
        (scaleOn (fiber w a) (3 / 5 : K) w)) := by
  rw [← F.map_piecewise_add]
  unfold coeff
  rw [← spread_fixed h hab (fun i => vec K (w i))]
  congr 1
  funext i
  by_cases hi : w i = some a
  · simp [piecewise, scaleOn, hi, spread_axis K hab]
  simp [piecewise, scaleOn, hi, spread_other hi (hb i)]

/-- A maximal support word only receives the two extreme terms in a plane expansion. -/
theorem spread_max [CharZero K] {F : Form K I} (h : SOFixed F)
    (hc : Fintype.card I ≤ 20) (w : I → Label)
    (hw : ∀ v, palette w ⊂ palette v → coeff F v = 0)
    {a : Axis} (ha : (fiber w a).Nonempty) :
    coeff F w = ((3 / 5 : K) ^ (fiber w a).card +
      (4 / 5 : K) ^ (fiber w a).card) * coeff F w := by
  obtain ⟨b, hb⟩ := spare hc w
  have hab : a ≠ b := by
    obtain ⟨i, hi⟩ := ha
    exact fun e => hb i ((mem_fiber.mp hi).trans (congrArg some e))
  let t := fiber w a
  let f := fun s : Finset I =>
    F (s.piecewise (fun _ => (4 / 5 : K) • vec K (some b))
      (scaleOn t (3 / 5 : K) w))
  have hsub : ({∅, t} : Finset (Finset I)) ⊆ t.powerset := by
    intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp
  have he : ∑ s ∈ ({∅, t} : Finset (Finset I)), f s = ∑ s ∈ t.powerset, f s := by
    apply sum_subset hsub
    intro s hs hne
    simp only [mem_insert, mem_singleton, not_or] at hne
    apply mixed_zero
    apply hw
    exact palette_grows hb (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs, hne.2⟩)
      (ne_empty_iff_nonempty.mp hne.1)
  have hzero : f ∅ = (3 / 5 : K) ^ t.card * coeff F w := by
    simpa only [f, piecewise_empty] using scale_coeff F t (3 / 5 : K) w
  have hfull : f t = (4 / 5 : K) ^ t.card * coeff F w := by
    have hpaint : t.piecewise (fun _ => (4 / 5 : K) • vec K (some b))
        (scaleOn t (3 / 5 : K) w) = scaleOn t (4 / 5 : K) (paint w t b) := by
      funext i
      by_cases hi : i ∈ t <;> simp [piecewise, scaleOn, paint, hi]
    unfold f
    rw [hpaint, scale_coeff, paint_all hb, perm_coeff h hc]
  have ht : (∅ : Finset I) ∉ ({t} : Finset (Finset I)) := by
    exact fun hh => ha.ne_empty (mem_singleton.mp hh).symm
  rw [sum_insert ht, sum_singleton, hzero, hfull, ← add_mul] at he
  exact (spread_sum h w hab hb).trans he.symm

theorem leg_lt (n : ℕ) (hn : 3 ≤ n) : 3 ^ n + 4 ^ n < (5 : ℕ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [pow_succ, pow_succ, pow_succ]
    omega

theorem leg_eq [CharZero K] (n : ℕ)
    (h : (3 / 5 : K) ^ n + (4 / 5 : K) ^ n = 1) : n = 2 := by
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by exact pow_ne_zero _ (by norm_num))] at h
  have hn : (3 : ℕ) ^ n + 4 ^ n = 5 ^ n := by
    apply Nat.cast_injective (R := K)
    simpa using h
  have hu : n < 3 := by
    by_contra! hh
    exact (leg_lt n hh).ne hn
  have h₀ : n ≠ 0 := by intro e; subst n; contradiction
  have h₁ : n ≠ 1 := by intro e; subst n; contradiction
  omega

/-- The only unrestricted label is the fixed line. -/
def Paired (w : I → Label) : Prop :=
  ∀ a, (fiber w a).Nonempty → (fiber w a).card = 2

theorem exists_paired [CharZero K] {F : Form K I} (h : SOFixed F)
    (hc : Fintype.card I ≤ 20) (hn : F ≠ 0) :
    ∃ w, Paired w ∧ coeff F w ≠ 0 := by
  have hh : ∃ w, coeff F w ≠ 0 := by
    by_contra! hh
    exact hn (coeff_zero hh)
  let s := univ.filter fun w : I → Label => coeff F w ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨u, hu⟩ := hh
    exact ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
  obtain ⟨w, hw, hm⟩ := exists_max_image s (fun w => (palette w).card) hs
  have hne := (mem_filter.mp hw).2
  have hw' : ∀ v, palette w ⊂ palette v → coeff F v = 0 := by
    intro v hv
    by_contra hv'
    exact (card_lt_card hv).not_ge (hm v (mem_filter.mpr ⟨mem_univ _, hv'⟩))
  refine ⟨w, ?_, hne⟩
  intro a ha
  apply leg_eq (K := K)
  exact mul_right_cancel₀ hne ((spread_max h hc w hw' ha).symm.trans (one_mul _).symm)

end IsoInvariant
