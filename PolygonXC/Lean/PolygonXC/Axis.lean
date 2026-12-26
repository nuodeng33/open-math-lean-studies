module

public import PolygonXC.Samples
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp

/-! Strict supporting lines, reversal and the planar duality of their slacks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC

variable {I : Type} [LinearOrder I]

private theorem separate_real {s t : Finset ℝ} (h : ∀ a ∈ s, ∀ b ∈ t, a < b) :
    ∃ c : ℝ, (∀ a ∈ s, a < c) ∧ (∀ b ∈ t, c < b) := by
  by_cases hs : s.Nonempty
  · by_cases ht : t.Nonempty
    · obtain ⟨c,h₁,h₂⟩ := exists_between (h _ (s.max'_mem hs) _ (t.min'_mem ht))
      exact ⟨c, fun a ha => lt_of_le_of_lt (s.le_max' a ha) h₁,
        fun b hb => lt_of_lt_of_le h₂ (t.min'_le b hb)⟩
    · refine ⟨s.max' hs + 1, fun a ha => ?_, fun b hb => False.elim (ht ⟨b,hb⟩)⟩
      linarith [s.le_max' a ha]
  · by_cases ht : t.Nonempty
    · refine ⟨t.min' ht - 1, fun a ha => False.elim (hs ⟨a,ha⟩), fun b hb => ?_⟩
      linarith [t.min'_le b hb]
    exact ⟨0, fun a ha => False.elim (hs ⟨a,ha⟩), fun b hb => False.elim (ht ⟨b,hb⟩)⟩

variable {x y : I → ℝ}

theorem Chain.supports [Fintype I] (h : Chain x y) : ∃ s, Supports x y s := by
  classical
  have hs (j : I) : ∃ c : ℝ, ∀ i, i ≠ j → 0 < y i - y j - c * (x i - x j) := by
    let left := (Finset.univ.filter fun i => i < j).image
      (fun i => (y j - y i) / (x j - x i))
    let right := (Finset.univ.filter fun i => j < i).image
      (fun i => (y i - y j) / (x i - x j))
    have sep : ∀ a ∈ left, ∀ b ∈ right, a < b := by
      intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
      have hij := (Finset.mem_filter.mp hi).2
      have hjk := (Finset.mem_filter.mp hk).2
      exact (div_lt_div_iff₀ (sub_pos.mpr (h.mono hij)) (sub_pos.mpr (h.mono hjk))).mpr
        (h.turn _ _ _ hij hjk)
    obtain ⟨c, hl, hr⟩ := separate_real sep
    refine ⟨c, fun i hij => ?_⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h₁ := hl _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i,hlt⟩))
      linarith only [(div_lt_iff₀ (sub_pos.mpr (h.mono hlt))).mp h₁]
    · have h₁ := hr _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i,hgt⟩))
      linarith only [(lt_div_iff₀ (sub_pos.mpr (h.mono hgt))).mp h₁]
  choose s h₁ using hs
  refine ⟨s, ?_, fun i j => h₁ j i⟩
  intro i j hij
  by_contra! hji
  linarith only [h₁ j i hij.ne, h₁ i j hij.ne', mul_nonneg (sub_nonneg.mpr hji)
    (sub_nonneg.mpr (h.mono hij).le)]

structure Axis (I : Type) [LinearOrder I] where
  x : I → ℝ
  y : I → ℝ
  s : I → ℝ
  mx : StrictMono x
  ms : StrictMono s
  strict : ∀ i j, i ≠ j → 0 < y i - y j - s j * (x i - x j)

namespace Axis

variable (p : Axis I)

def d (i j : I) := p.y i - p.y j - p.s j * (p.x i - p.x j)

@[simp] theorem diag (i : I) : p.d i i = 0 := by simp [d]

theorem pos {i j : I} (h : i ≠ j) : 0 < p.d i j := p.strict i j h

theorem nn (i j : I) : 0 ≤ p.d i j := by
  by_cases h : i = j
  · simp [h]
  exact (p.pos h).le

def mirror : Axis Iᵒᵈ where
  x i := -p.x i
  y i := p.y i
  s i := -p.s i
  mx := fun _ _ h => neg_lt_neg (p.mx h)
  ms := fun _ _ h => neg_lt_neg (p.ms h)
  strict i j hij := by linarith only [p.strict i j hij]

def dual : Axis Iᵒᵈ where
  x i := -p.s i
  y i := p.x i * p.s i - p.y i
  s i := -p.x i
  mx := fun _ _ h => neg_lt_neg (p.ms h)
  ms := fun _ _ h => neg_lt_neg (p.mx h)
  strict i j hij := by linarith only [p.strict j i (Ne.symm hij)]

@[simp] theorem mirror_d (i j : Iᵒᵈ) : p.mirror.d i j = p.d i j := by
  simp only [mirror, d]
  ring

@[simp] theorem dual_d (i j : Iᵒᵈ) : p.dual.d i j = p.d j i := by
  simp only [dual, d]
  ring

theorem split (i j k : I) :
    p.d i j = p.d i k + p.d k j + (p.x i - p.x k) * (p.s k - p.s j) := by
  unfold d
  ring

theorem bound {i j a b : I} (hai : a ≤ i) (hib : i ≤ b) (haj : a ≤ j) (hjb : j ≤ b) :
    p.d i j ≤ (p.x b - p.x a) * (p.s b - p.s a) := by
  rcases le_total i j with hij | hji
  · have hm := mul_le_mul (sub_le_sub (p.mx.monotone hjb) (p.mx.monotone hai))
      (sub_le_sub (p.ms.monotone hjb) (p.ms.monotone hai))
      (sub_nonneg.mpr (p.ms.monotone hij)) (sub_nonneg.mpr (p.mx.monotone (hai.trans hib)))
    linarith only [hm, p.nn j i, p.split i i j, p.diag i]
  · have hm := mul_le_mul (sub_le_sub (p.mx.monotone hib) (p.mx.monotone haj))
      (sub_le_sub (p.ms.monotone hib) (p.ms.monotone haj))
      (sub_nonneg.mpr (p.ms.monotone hji)) (sub_nonneg.mpr (p.mx.monotone (hai.trans hib)))
    linarith only [hm, p.nn j i, p.split i i j, p.diag i]

theorem rise {i j a b c e : I} (h₀ : j ≤ a) (h₁ : a ≤ b) (h₂ : b ≤ c)
    (h₃ : c ≤ e) (h₄ : e ≤ i) : (p.x e - p.x c) * (p.s b - p.s a) ≤ p.d i j := by
  have h := mul_le_mul (sub_le_sub (p.mx.monotone h₄) (p.mx.monotone h₂))
    (sub_le_sub le_rfl (p.ms.monotone h₀)) (sub_nonneg.mpr (p.ms.monotone h₁))
    (sub_nonneg.mpr (p.mx.monotone (h₂.trans (h₃.trans h₄))))
  linarith only [p.split i j b, p.nn i b, p.nn b j, h]

theorem fall {i j a b c e : I} (h₀ : i ≤ a) (h₁ : a ≤ b) (h₂ : b ≤ c)
    (h₃ : c ≤ e) (h₄ : e ≤ j) : (p.x b - p.x a) * (p.s e - p.s c) ≤ p.d i j := by
  have h := mul_le_mul (sub_le_sub le_rfl (p.mx.monotone h₀))
    (sub_le_sub (p.ms.monotone h₄) (p.ms.monotone h₂)) (sub_nonneg.mpr (p.ms.monotone h₃))
    (sub_nonneg.mpr (p.mx.monotone (h₀.trans h₁)))
  linarith only [p.split i j b, p.nn i b, p.nn b j, h]

end Axis
end PolygonXC
