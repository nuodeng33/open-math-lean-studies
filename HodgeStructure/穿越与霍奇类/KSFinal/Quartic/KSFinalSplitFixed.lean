import KSFinalQuarticRaw

namespace KSFinal
noncomputable section
namespace Quartic


open KSFull KSFinal.Actual KSFinal.Forms KSClifford
variable {d : ℚ} {x y : Fin 8 → ℝ}

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


theorem split_unique (hd : d ≠ 0) {u v : QMat} (hu : u∈(system hd).Z)
    (hv : v∈(system hd).Z) (h : u + (system hd).E 0*v=0) : u=0 ∧ v=0 := by
  let F := system hd
  have ha := congrArg (F.τ 1) h
  change F.τ 1 (u + F.E 0*v)=F.τ 1 0 at ha
  rw [map_add,map_zero,F.τ_mul,F.τ_letter,ite_eq_right (by decide),
    (F.mem_Z _).mp hu,(F.mem_Z _).mp hv,neg_mul] at ha
  have hx : (2:ℚ) • u = 0 := by
    rw [two_smul]
    calc
      _ = (u + F.E 0*v) + (u + -(F.E 0*v)) := by abel
      _ = 0 := by rw [h,ha,add_zero]
  have hz := (smul_eq_zero.mp hx).resolve_left (by norm_num : (2:ℚ) ≠ 0)
  rw [hz,zero_add] at h
  exact ⟨hz,(F.isUnit 0).mul_left_cancel (h.trans (mul_zero _).symm)⟩

theorem shared_selfadjoint (hd : d ≠ 0) (E : QMat)
    (he : (system hd).shared 0 E)
    (h : (adjoint Actual.χ Actual.skew).ρ E = E) :
    ∃ a b : ℚ, E = a • (1:QMat) + b • (system hd).E 0 := by
  let F := system hd
  let J := adjoint Actual.χ Actual.skew
  have hf (i) : J.ρ (F.E i) = F.E i := (adjoint_fixed _ _ _).mpr (compatible hd i)
  obtain ⟨u,hu,v,hv,rfl⟩ := (F.shared_iff Actual.χ Actual.skew hf (by decide)
    (by decide) 0 E).mp he
  have ha : J.ρ u ∈ F.Z := F.reverse_commutes J hf ⟨u,hu⟩
  have hb : J.ρ v ∈ F.Z := F.reverse_commutes J hf ⟨v,hv⟩
  have hm : J.ρ v * F.E 0 = F.E 0 * J.ρ v :=
    ((F.τ_fixed 0 _).mp ((F.mem_Z _).mp hb 0)).symm
  have hh : (J.ρ u-u) + F.E 0*(J.ρ v-v) = 0 := by
    change J.ρ (u + F.E 0*v)=u + F.E 0*v at h
    rw [map_add,J.reverse,hf,hm] at h
    rw [mul_sub,sub_add_sub_comm,h,sub_self]
  obtain ⟨hx,hy⟩ := split_unique hd (F.Z.sub_mem ha hu) (F.Z.sub_mem hb hv) hh
  have hz := F.common_scalar Actual.χ Actual.skew hf (Or.inr (by decide)) (by decide)
  obtain ⟨a,ha'⟩ := hz u hu (sub_eq_zero.mp hx)
  obtain ⟨b,hb'⟩ := hz v hv (sub_eq_zero.mp hy)
  exact ⟨a,b,by rw [← ha',← hb',mul_smul_comm,mul_one]⟩

theorem rational_divisors (hd : d ≠ 0) (h : complete d x y) (hp : vDot ℝ d x y=0)
    {D : QMat} (hv : typeTwo d x y D) :
    ∃ a b : ℚ, D = a • actual.χ + b • (pos d * actual.χ) := by
  obtain ⟨E,hE,hh,rfl⟩ := split_two hp D hv
  have hs : (system hd).shared 0 E :=
    (shared_period_iff ℝ hd _).mpr ((h _).mp hE)
  obtain ⟨a,b,he⟩ := shared_selfadjoint hd E hs
    ((adjoint_fixed Actual.χ Actual.skew _).mpr hh)
  have hc : actual.χ * (system hd).E 0 = pos d * actual.χ := by
    have hu := (compatible hd 0).symm
    change _ = (pos d).transpose.transpose * actual.χ at hu
    rw [Matrix.transpose_transpose] at hu
    exact hu
  exact ⟨a,b,by rw [he,mul_add,mul_smul_comm,mul_smul_comm,mul_one,hc]⟩

end Quartic
end
end KSFinal
