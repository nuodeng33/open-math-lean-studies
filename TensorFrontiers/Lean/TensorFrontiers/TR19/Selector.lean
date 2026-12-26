module

public import TensorFrontiers.TR19.Formula
public import TensorFrontiers.TR19.Grid

@[expose] public section
set_option autoImplicit false
noncomputable section
open TensorFrontiers.Exact StructureCompetition.RealProjection Set
open scoped Polynomial Classical

namespace TensorFrontiers.TR19


open Grid

/-- Separate every pair of distinct roots with one positive spacing.
The extra value 1 handles the singleton case. -/
def spacings (Z : Finset ℝ) : Finset ℝ :=
  insert 1 (((Z ×ˢ Z).filter fun z => z.1 ≠ z.2).image fun z => |z.1 - z.2|)

theorem spacing_ne (Z : Finset ℝ) : (spacings Z).Nonempty := ⟨1,Finset.mem_insert_self ..⟩

def spacing (Z : Finset ℝ) : ℝ := (spacings Z).min' (spacing_ne Z)

theorem spacing_pos (Z : Finset ℝ) : 0 < spacing Z := by
  have hh : spacing Z ∈ spacings Z := Finset.min'_mem _ _
  rcases Finset.mem_insert.mp hh with hp|hp
  · rw [hp]
    exact zero_lt_one
  obtain ⟨⟨x,y⟩,hy,he⟩ := Finset.mem_image.mp hp
  rw [← he]
  exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hy).2)

theorem spacing_le {Z : Finset ℝ} {x y : ℝ} (hx : x ∈ Z) (hy : y ∈ Z) (h : x ≠ y) :
    spacing Z ≤ |x-y| :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,h⟩,rfl⟩))

def sep (Z : Finset ℝ) : ℚ := 1 / ((⌊1 / spacing Z⌋₊ : ℚ) + 1)

theorem sep_pos (Z : Finset ℝ) : 0 < sep Z := by unfold sep; positivity

theorem sep_le (Z : Finset ℝ) : (sep Z : ℝ) ≤ spacing Z := by
  unfold sep
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have h := (div_lt_iff₀ (spacing_pos Z)).mp (Nat.lt_floor_add_one (1 / spacing Z))
  rw [mul_comm]
  exact h.le

variable {d : ℕ} (n : Fin d → ℕ)

/-- Only univariate roots of the integer guard family occur. -/
def pool := (table n).boundaryRoots (level n)

def mesh := resolution n (sep (pool n))

def isolated := (pool n).filter fun r =>
  r ∈ Set.Icc (leftEndpoint n (mesh n) : ℝ) (rightEndpoint n (mesh n) : ℝ)

/-- Independent finite selector. There is no lifting of root stacks here. -/
def ratioByGrid := Real.sqrt (∑ r ∈ isolated n, r)

variable (hn : ∀ i, 0 < n i)
include hn

theorem isolated_singleton : isolated n = {tau n ^ 2} := by
  have hZ : tau n ^ 2 ∈ pool n := Test.boundary_mem (table_sound n) (selected n hn)
  ext r
  rw [isolated,Finset.mem_filter,Finset.mem_singleton,mesh]
  constructor
  · rintro ⟨hr,hg⟩
    exact (grid_isolates n hn _ (sep_pos (pool n)) r
      (fun h => (sep_le _).trans (spacing_le hr hZ h))).mp hg
  rintro rfl
  exact ⟨hZ,(grid_isolates n hn _ (sep_pos (pool n)) _ (fun h => (h rfl).elim)).mpr rfl⟩

theorem exact_grid : ratioByGrid n = tau n := by
  rw [ratioByGrid,isolated_singleton n hn,Finset.sum_singleton,Real.sqrt_sq (tau_pos n hn).le]

theorem selectors_agree : ratioByGrid n = ratio n :=
  (exact_grid n hn).trans (exact_ratio n hn).symm

end TensorFrontiers.TR19
