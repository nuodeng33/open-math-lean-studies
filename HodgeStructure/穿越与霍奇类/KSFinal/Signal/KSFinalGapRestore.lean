import KSFinalGapTwice

namespace KSFinal
noncomputable section
namespace Gap
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

open Criterion

theorem double_average {δ : ℚ} (g : QMat) (hg : (adjoint χ skew).ρ g= -g)
    (hg' : g*g=δ • (1:QMat)) (M : Actual.O) (ha : Alt (kernel χ M))
    (he : Signal.ad g*M=M*Signal.ad g) :
    unpack χ (Signal.ad g*(Signal.ad g*M))= ((4:ℚ)/3*δ) • kernel χ M := by
  have hs : Low.symmetric (kernel χ M) :=
    funext fun i => funext fun j => funext fun k => funext fun l => ha.flip i j k l
  have halt : Low.alternating (kernel χ M) :=
    fun i j k l => ⟨ha.first i j k l,ha.middle i j k l,ha.cycle i j k l⟩
  have hv := fixed_packet g hg M ha he
  have hh := congrArg Matrix.transpose hg'
  rw [Matrix.transpose_mul,Matrix.transpose_smul,Matrix.transpose_one] at hh
  rw [unpack_val,double_derivative g hg,agrees_alt _ (Low.double_symmetric hs hv)
    (Low.skew_double g.transpose halt),Low.restore hs hv halt hh,smul_smul,smul_smul]
  congr 1
  ring

theorem pair_average (M : Actual.O) (ha : Alt (kernel χ M))
    (hm : M∈Signal.equivariant (system hd) 0) (i k : Axis)
    (hi : i≠0) (hk : k≠0) (hik : i≠k) :
    unpack χ (M*((system hd).τ i*(system hd).τ k))=(1/3:ℚ) • kernel χ M := by
  let F := system hd
  let g := F.E i*F.E k
  let δ := -(F.ν i*F.ν k)
  have hg : (adjoint χ skew).ρ g= -g := by
    unfold g F
    rw [Adjoint.reverse,Signal.system_adj hd,Signal.system_adj hd,
      Family.anti _ k i hik.symm]
  have he : Signal.ad g*M=M*Signal.ad g := by
    apply LinearMap.ext
    intro x
    change Signal.ad g (M x)=M (Signal.ad g x)
    rw [Signal.ad_val,Signal.ad_val]
    exact (hm i hi k hk hik x).symm
  have h2 : Signal.ad g*Signal.ad g=(2*δ) • (1-F.τ i*F.τ k) := by
    apply LinearMap.ext
    intro x
    change Signal.ad g (Signal.ad g x)=(2*δ) • (x-F.τ i (F.τ k x))
    rw [Signal.ad_val,Signal.ad_val]
    exact Signal.double_ad F i k hik x
  have hv := double_average g hg (Signal.generator_square F i k hik) M ha he
  have hf : unpack χ M=kernel χ M := by
    rw [unpack_val,ha.value,inv_smul_smul₀ (by norm_num : (24:ℚ)≠0)]
  rw [he,← mul_assoc,he,mul_assoc,h2,mul_smul_comm,mul_sub,mul_one,map_smul,map_sub,hf] at hv
  have hδ : δ≠0 := neg_ne_zero.mpr (mul_ne_zero (F.nz i) (F.nz k))
  change _=((4:ℚ)/3*δ) • kernel χ M at hv
  have hp : (2*δ) • (kernel χ M - (1/3:ℚ) • kernel χ M)=
      ((4:ℚ)/3*δ) • kernel χ M := by module
  have hz := smul_right_injective _ (mul_ne_zero (by norm_num : (2:ℚ)≠0) hδ)
    (hv.trans hp.symm)
  rw [sub_eq_add_neg,sub_eq_add_neg] at hz
  exact neg_inj.mp (add_left_cancel hz)

end Gap
end
end KSFinal
