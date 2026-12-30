import LoomMeasured
namespace Sections
open Module Submodule
noncomputable section
variable {K : Type*} [Field K]
variable (e : Bool) (n : ℕ)

theorem common_rank3 (K : Type*) [Field K] (c d : ℕ) :
    rectangular (copies3 K e n) c d = min c d * (3*n) := by
  let b := copies3 K e n
  have hlo : hit b 0 (3*n) := by rw [←copies3_size (K:=K) n]; exact blankL b
  have hhi : hit b (3*n) 0 := by rw [←copies3_size (K:=K) n]; exact blankR b
  apply le_antisymm
  · obtain ⟨T,S,h,he,hs⟩ := hlo
    obtain ⟨U,D,hu,hu0,hd⟩ := hhi
    have hx := compare b c d h
    have hy := compare b c d hu
    unfold value at hx hy
    rw [copies3_size,he,hs] at hx
    rw [copies3_size,hu0,hd] at hy
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    exact le_min (by simpa [b] using hx) (by simpa [b] using hy)
  · obtain ⟨T,S,h,hd⟩ := chosen b c d
    have h1 := copy_bound e n (show hit b _ _ from ⟨T,S,h,rfl,rfl⟩)
    unfold allowed at h1
    change _ ≤ rectangular b c d
    rw [←hd,value,copies3_size]
    calc
      _ ≤ min c d * ((3*n-finrank K T)+(3*n-finrank K S)) := by
        apply Nat.mul_le_mul_left; omega
      _ ≤ _ := by
        rw [Nat.mul_add]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (min_le_left _ _))
          (Nat.mul_le_mul_right _ (min_le_right _ _))

end
end Sections
