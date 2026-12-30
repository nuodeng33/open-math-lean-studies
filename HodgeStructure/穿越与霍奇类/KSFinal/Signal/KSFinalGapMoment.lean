import KSFinalGapRestore

namespace KSFinal
noncomputable section
namespace Gap
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

open Criterion

theorem row_average (M : Actual.O) (ha : Alt (kernel χ M))
    (hm : M∈Signal.equivariant (system hd) 0) (i : Axis) (hi : i∈indices) :
    (∑ k∈indices, unpack χ (M*((system hd).τ i*(system hd).τ k)))=
      (10/3:ℚ) • kernel χ M := by
  let F := system hd
  have he : F.τ i*F.τ i=1 := LinearMap.ext (F.τ_involution i)
  have hx : unpack χ M=kernel χ M := by
    rw [unpack_val,ha.value,inv_smul_smul₀ (by norm_num : (24:ℚ)≠0)]
  have h₀ : i≠0 := (Finset.mem_erase.mp hi).1
  have hs (k) (hk : k∈indices.erase i) :
      unpack χ (M*(F.τ i*F.τ k))=(1/3:ℚ) • kernel χ M :=
    pair_average hd M ha hm i k h₀ (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      (Finset.mem_erase.mp hk).1.symm
  rw [← Finset.sum_erase_add _ _ hi,Finset.sum_congr rfl hs,Finset.sum_const,
    Finset.card_erase_of_mem hi,show indices.card=8 by decide +kernel,he,mul_one,hx]
  rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul,
    show ((↑(8-1:ℕ):ℚ)*(1/3))=7/3 by norm_num]
  have h₁ := add_smul (7/3:ℚ) (1:ℚ) (kernel χ M)
  rw [one_smul,show (7/3:ℚ)+1=10/3 by norm_num] at h₁
  exact h₁.symm

theorem fixed_average (M : Actual.O) (ha : Alt (kernel χ M))
    (hm : M∈Signal.equivariant (system hd) 0) :
    unpack χ (M*(mass hd*mass hd))=(80/3:ℚ) • kernel χ M := by
  rw [mass,Finset.sum_mul,Finset.mul_sum,map_sum]
  have he (i) (hi : i∈indices) :
      unpack χ (M*((system hd).τ i*∑ k∈indices, (system hd).τ k)) =
        (10/3:ℚ) • kernel χ M := by
    rw [Finset.mul_sum,Finset.mul_sum,map_sum,row_average hd M ha hm i hi]
  rw [Finset.sum_congr rfl he,Finset.sum_const,show indices.card=8 by decide +kernel]
  rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul]
  norm_num

theorem prescribed (G : Energy ℚ Arr) (M : Actual.O) (ha : Alt (kernel χ M))
    (hm : M∈Signal.equivariant (system hd) 0)
    (hz : unpack χ (M*removed hd B)=0) :
    (form G).B M (M*residue hd B)=(80/3:ℚ)*(form G).sq M := by
  rw [form_alt G M _ ha,residue,mul_sub,map_sub,fixed_average hd M ha hm,hz,sub_zero,map_smul,
    smul_eq_mul]
  rfl

end Gap
end
end KSFinal
