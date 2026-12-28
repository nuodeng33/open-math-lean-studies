module

public import LogRank.ShiftMass

/-! A simultaneous quadrature estimate on a grid of subwords. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


variable {T : I → Y → Y}
variable {J : Type} [Fintype J]

/-- The set of values obtained by skipping an arbitrary subset of the listed maps.
Repeated visits do not change this set. -/
def grid (T : I → Y → Y) : List I → Y → Finset Y
  | [], y => {y}
  | i :: L, y => grid T L y ∪ (grid T L y).image (T i)

omit [Fintype I] [Fintype Y] in
theorem grid_cons {i : I} {L : List I} {y z : Y} (hz : z ∈ grid T L y) :
    z ∈ grid T (i::L) y ∧ T i z ∈ grid T (i::L) y := by
  rw [grid]
  exact ⟨mem_union_left _ hz,mem_union_right _ (mem_image_of_mem _ hz)⟩

theorem small_point [Nonempty Y] (w : Y → J → ℝ) :
    ∃ y, (Fintype.card Y:ℝ) * (w y ⬝ᵥ w y) ≤ mass w := by
  by_contra! h
  have hs := sum_lt_sum_of_nonempty univ_nonempty (fun y _ => h y)
  rw [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum] at hs
  exact lt_irrefl _ hs

/-- One grid, chosen before any test vector. The vector u keeps multiplicities
in the sum, including in the presence of repeated visits. -/
theorem small_grid [Nonempty I] [Nonempty Y] (ht : Uniform T)
    (hb : ∀ i, Function.Bijective (T i))
    (k : ℕ) {w : Y → J → ℝ} (hc : ∑ y, w y = 0) :
    ∃ (L : List I) (y : Y) (u : J → ℝ), L.length = k ∧
      (Fintype.card Y:ℝ) * (u ⬝ᵥ u) ≤ 2^k * mass w ∧
      ∀ (v : J → ℝ) (c : ℝ), (∀ z ∈ grid T L y, w z ⬝ᵥ v = c) →
        u ⬝ᵥ v = 2^k * c := by
  induction k generalizing w with
  | zero =>
    obtain ⟨y,hy⟩ := small_point w
    exact ⟨[],y,w y,rfl,by simpa using hy,fun v c he => by
      simpa using he y (by simp [grid])⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := double_pick ht hc
    obtain ⟨L,y,u,hl,hu,he⟩ := ih (double_center (hb i) hc)
    refine ⟨i::L,y,u,by simp [hl],hu.trans ?_,?_⟩
    · rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    intro v c h
    rw [pow_succ,mul_assoc]
    apply he
    intro z hz
    obtain ⟨ha,hb'⟩ := grid_cons (i := i) hz
    rw [doubleAt,add_dotProduct,h _ ha,h _ hb',two_mul]

end LogRank.Translates
