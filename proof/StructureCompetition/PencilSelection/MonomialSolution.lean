module

public import StructureCompetition.PencilSelection.WeakRecipe

/-!
# Exact solutions near the centered monomial

ONE-DIRECTION.md §1. The upper two entries of the 44-degree target
are matched by degree and alignment. All 43 lower entries are
matched by the certified analytic inverse.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff

def centered44 (Y : ℝ[X]) : Prop := Y.Monic ∧ Y.natDegree = 44 ∧ Y.coeff 43 = 0

def lowTarget (Y : ℝ[X]) : SeedVector := fun i => Y.coeff i.val

variable {P : Prefix} {F G w Y : ℝ[X]} {x : SeedVector}

theorem WeakRecipe.centered (h : WeakRecipe P F G) (hw : w ∈ P.V) : centered44 (F*G+w) := by
  have hs := h.standard
  have hd : (F*G).natDegree = 44 := by rw [hs.first.natDegree_mul hs.second,hs.deg1,hs.deg2]
  have hl : w.natDegree < (F*G).natDegree :=
    (bounded_V P _ hw).trans_lt (by rw [hd];decide)
  refine ⟨(hs.first.mul hs.second).add_of_left (degree_lt_degree hl),
    (natDegree_add_eq_left_of_natDegree_lt hl).trans hd,?_⟩
  have ha : F ∈ alignedRows 6 0 :=
    aligned_square (i := 3) (by decide) (prefix_aligned P) h.square.1
  have hb : G ∈ alignedRows 5 0 :=
    aligned_iff.mpr ⟨hs.deg2.le,by
      rw [mul_zero,zero_mul];exact weak_center_G hs h.square.2⟩
  have ht : F*G+w ∈ alignedRows 11 0 := (alignedRows 11 0).add_mem
    (aligned_mul (i := 6) (j := 5) (by decide) (by decide) ha hb)
    (aligned_lower (bounded_V P) (by decide) hw)
  simpa only [mul_zero,zero_mul] using (aligned_iff.mp ht).2

theorem centered44.ext {Q : ℝ[X]} (h : centered44 Y) (k : centered44 Q)
    (he : lowTarget Y = lowTarget Q) : Y = Q := by
  ext i
  by_cases hi : i < 43
  · exact congrFun he ⟨i,hi⟩
  rcases (show i=43 ∨ i=44 ∨ 44 < i by omega) with rfl|rfl|ht
  · rw [h.2.2,k.2.2]
  · exact (show Y.coeff 44 = 1 from h.2.1 ▸ h.1.coeff_natDegree).trans
      (show Q.coeff 44 = 1 from k.2.1 ▸ k.1.coeff_natDegree).symm
  rw [coeff_eq_zero_of_natDegree_lt (h.2.1.trans_lt ht),
    coeff_eq_zero_of_natDegree_lt (k.2.1.trans_lt ht)]

theorem seedU_zero (i : ℕ) (x : SeedVector) : (seedU i x).coeff 0 = 0 := by
  simp [seedU,Prefix.H,coeff_X_pow]

theorem seed_recipe (h : x ∈ jetBox seedCenter) :
    WeakRecipe (seedPrefix x) (seedF x) (seedG x) :=
  ⟨(seed_residue h).ne,
    ⟨slot 15 x,seedLow 16 x,seedLow 23 x,seedLow_le ..,seedLow_le ..,rfl⟩,
    ⟨_,seedU_mem 7 x,_,seedU_mem 11 x,seedU_zero ..,seedU_zero ..,
      slot 30 x,_,seedV_mem 31 x,rfl⟩⟩

theorem monomial_solution (h : centered44 Y) (hy : ‖lowTarget Y‖ ≤ targetRadius) :
    let z := seedSolve (lowTarget Y)
    z ∈ Metric.ball seedCenter jetRadius ∧ (fderiv ℝ seedMap z).IsInvertible ∧
      ContDiffAt ℝ ω seedSolve (lowTarget Y) ∧
      WeakRecipe (seedPrefix z) (seedF z) (seedG z) ∧
      seedV 37 z ∈ (seedPrefix z).V ∧ seedY z = Y := by
  obtain ⟨hx,he,hd,ha⟩ := monomial_inverse hy
  have hr := seed_recipe (Metric.ball_subset_closedBall hx)
  exact ⟨hx,hd,ha,hr,seedV_mem 37 _,(hr.centered (seedV_mem 37 _)).ext h he⟩

end
end StructureCompetition.PencilSelection
