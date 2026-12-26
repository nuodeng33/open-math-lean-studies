module
public import MenuNumber

@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset
/-- The paper's fixed-D passage uses a geometric upper bound V ≤ B/(1−r/(s−r+1)).
This telescoping proof retains the exact ratio, unlike (r+1)B, which would lose the
second-order logarithmic coefficient. -/
theorem shell_volume_window (s r : ℕ) (hr : 2*r≤s) :
    let V := ∑j∈range (r+1),(s.choose j : ℝ)
    let B := (s.choose r : ℝ)
    B ≤ V ∧ V ≤ B / (1-(r:ℝ)/(s-r+1)) := by
  let C (j : ℕ) := (s.choose j : ℝ)
  let V := ∑j∈range (r+1),C j
  let q : ℝ := (s:ℝ)-r+1
  have hs : (2:ℝ)*r ≤ s := by exact_mod_cast hr
  have hp : 0<q := by dsimp [q];linarith [Nat.cast_nonneg (α:=ℝ) r]
  have hp' : 0<1-(r:ℝ)/q := sub_pos.mpr ((div_lt_one hp).mpr (by dsimp [q]; linarith))
  change C r ≤ V ∧ V ≤ C r / (1-(r:ℝ)/q)
  have step (j : ℕ) (hj : j<r) : C j * q ≤ (r:ℝ) * C (j+1) := by
    have hjs : j≤s := by omega
    have hj' : (j:ℝ)+1 ≤ r := by exact_mod_cast hj
    have he := congrArg (fun v : ℕ => (v:ℝ)) (Nat.choose_succ_right_eq s j)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hjs] at he
    calc
      _ ≤ C j *((s:ℝ)-j) := by apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _);dsimp [q];linarith
      _ = C (j+1)*((j:ℝ)+1) := he.symm
      _ ≤ C (j+1)*(r:ℝ) := mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  have e := Finset.sum_le_sum (s:=range r) (fun j hj => step j (mem_range.mp hj))
  rw [←Finset.sum_mul,←Finset.mul_sum] at e
  have vu : V = ∑j∈range r,C j + C r := Finset.sum_range_succ C r
  have vd : V = (∑j∈range r,C (j+1)) + 1 := by rw [show V= _ from Finset.sum_range_succ' C r];simp [C]
  have hu : ∑j∈range r,C j = V - C r := by linarith
  have hd : ∑j∈range r,C (j+1) = V - 1 := by linarith
  rw [hu,hd] at e
  refine ⟨?_,(le_div_iff₀ hp').mpr ?_⟩
  · rw [vu]; exact le_add_of_nonneg_left (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  · apply (mul_le_mul_iff_left₀ hp).mp
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) r]
end StructureCompetition.Angular.WeightedCube
