module

public import StructureCompetition.BinaryForms.GridProduct

/-! Among m+1 fixed translates one projected paired difference clears the exponential target. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {t u : ℝ}

theorem grid_sine (J : List ℝ) (hu : t-1/16≤u) (hv : u≤t-1/16+1/64) :
    ∃ j : ℕ, j≤J.length ∧ (1/100:ℝ)^J.length≤|sineList (gridPoint u J.length j) J| := by
  by_cases hm : J.length=0
  · rw [List.length_eq_zero_iff.mp hm]
    exact ⟨0,by simp [sineList]⟩
  let m := J.length
  have hm' : 0<m := Nat.pos_of_ne_zero hm
  obtain ⟨hp,he⟩ := grid_monic t u (8*m) J
  obtain ⟨j,hj,hh⟩ := unit_grid_monic hp he
  have hs : 8*(m:ℝ)*(gridPoint u m j-u)=j := by
    rw [gridPoint,add_sub_cancel_left]
    field_simp
  refine ⟨j,hj,?_⟩
  have hk := grid_eval J (by positivity) hs (grid_point_bounds hj hu hv)
  apply le_of_mul_le_mul_left _ (show 0<(2*(8*(m:ℝ)))^m by positivity)
  rw [←mul_pow]
  exact le_trans (pow_le_pow_left₀ (by positivity)
    (by unfold m;linarith only [Nat.cast_nonneg J.length (α := ℝ)]) _) (hh.trans hk)

def gridShift (t : ℝ) (m k j : ℕ) := gridPoint (t-1/16-k/64) m j

theorem grid_translate {s : ℝ} (hs : s∈Icc 0 (2*π)) (t : ℝ) :
    ∃ k : ℕ, k<513 ∧ t-1/16≤s+(t-1/16-k/64) ∧ s+(t-1/16-k/64)≤t-1/16+1/64 := by
  have he := Nat.floor_le (show 0≤64*s by exact mul_nonneg (by norm_num) hs.1)
  refine ⟨⌊64*s⌋₊,?_,by linarith only [he],?_⟩
  · apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith only [he,hs.2,Real.pi_lt_four]
  linarith only [Nat.lt_floor_add_one (64*s)]

theorem projection_witness {d : ℕ} {J : List ℝ} {s : ℝ} (hm : 280*J.length<d)
    (t : ℝ) (hs : s∈Icc 0 (2*π)) :
    ∃ k : ℕ, k<513 ∧ ∃ j : ℕ, j≤J.length ∧ exp (-54*d/1000) ≤
    paired (shiftList (meshWidth d) J)
      (fun z => |coordAt (s+gridShift t J.length k j) z|^d) (cis t) := by
  obtain ⟨k,hk,hu,hv⟩ := grid_translate hs t
  obtain ⟨j,hj,he⟩ := grid_sine J hu hv
  refine ⟨k,hk,j,hj,?_⟩
  rw [gridShift,gridPoint,←add_assoc]
  exact projection_lower hm (grid_point_bounds hj hu hv) he

end
end StructureCompetition.BinaryForms
