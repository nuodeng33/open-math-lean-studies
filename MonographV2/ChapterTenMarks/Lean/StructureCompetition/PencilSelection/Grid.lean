module

public import StructureCompetition.PencilSelection.Selection

/-!
# Two alternating families of open affine intervals

PENCIL-SELECTION.md §3. A grid with mesh δ gives two families
of mutually disjoint open intervals of radius δ. We retain only
centers of bounded magnitude, so both rules use a common fallback
near the omitted projective point.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


def NearIndex (δ t : ℝ) (k : ℤ) : Prop := |t-k*δ| < δ

def parity (k : ℤ) : Bool := decide (k % 2 = 0)

theorem near_floor {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : NearIndex δ t ⌊t/δ⌋ := by
  have h₁ := (le_div_iff₀ hδ).mp (Int.floor_le (t/δ))
  have h₂ := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (t/δ))
  rw [NearIndex,abs_lt]
  constructor <;> linarith

theorem parity_distance {i j : ℤ} (he : parity i = parity j) (hne : i ≠ j) :
    (2:ℝ) ≤ |(i:ℝ)-j| := by
  have hm : i%2 = 0 ↔ j%2 = 0 := by simpa [parity] using he
  have hi : 2 ≤ |i-j| := by
    rw [le_abs]
    omega
  exact_mod_cast hi

theorem near_unique {δ t : ℝ} {i j : ℤ} (he : parity i = parity j)
    (hi : NearIndex δ t i) (hj : NearIndex δ t j) : i = j := by
  have hd := (abs_nonneg _).trans_lt hi
  by_contra hne
  have hm := mul_le_mul_of_nonneg_right (parity_distance he hne) hd.le
  rw [← abs_of_pos hd] at hm
  rw [← abs_mul,sub_mul,abs_of_pos hd] at hm
  have hz := abs_sub_le ((i:ℝ)*δ) t ((j:ℝ)*δ)
  rw [abs_sub_comm _ t] at hz
  exact (not_lt_of_ge hm) (hz.trans_lt (by unfold NearIndex at hi hj; linarith))

theorem near_open {δ t : ℝ} {k : ℤ} (h : NearIndex δ t k) :
    ∀ᶠ s in 𝓝 t, NearIndex δ s k :=
  (continuousAt_id.sub continuousAt_const).abs.eventually_lt continuousAt_const h

theorem uniform_intervals {Y : Type*} {p : (ℝ → Y) → ℝ → Prop}
    (h : ∀ t, ∃ f : ℝ → Y, ∀ᶠ s in 𝓝 t, p f s) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x, |x| ≤ B →
      ∃ f : ℝ → Y, ∀ s, |s-x| < δ → p f s := by
  let U := fun f : ℝ → Y => {z | ∀ᶠ s in 𝓝 z, p f s}
  have ho (f) : IsOpen (U f) := isOpen_iff_mem_nhds.mpr fun _ hz =>
    eventually_eventually_nhds.mpr hz
  have hc : Set.Icc (-B) B ⊆ ⋃ f, U f := by
    intro z _
    obtain ⟨f,hf⟩ := h z
    exact Set.mem_iUnion.mpr ⟨f,hf⟩
  obtain ⟨d,hd,hb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc ho hc
  refine ⟨min d 1,lt_min hd one_pos,min_le_right _ _,?_⟩
  intro x hx
  obtain ⟨f,hf⟩ := hb x (abs_le.mp hx)
  refine ⟨f,fun s hs => ?_⟩
  have hm : s ∈ Metric.ball x d := by
    rw [Metric.mem_ball,Real.dist_eq]
    exact hs.trans_le (min_le_left _ _)
  exact (show ∀ᶠ r in 𝓝 s, p f r from hf hm).self_of_nhds

end
end StructureCompetition.PencilSelection
