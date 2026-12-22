module

public import StructureCompetition.BinaryMode.Projection

/-! A real one-parameter family of pairwise distinct best rank-one approximations. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ} {T : Tensor m n}

def rawRay (s : ℝ) : Vec 2 := WithLp.toLp 2 ![1,s]
def ray (s : ℝ) := ‖rawRay s‖⁻¹ • rawRay s
def transverse (s : ℝ) : Vec 2 := WithLp.toLp 2 ![-s,1]

theorem rawRay_ne (s : ℝ) : rawRay s≠0 := by
  intro hz
  have h := congrArg (fun w : Vec 2 => w 0) hz
  exact one_ne_zero (show (1:ℝ)=0 from h)

theorem ray_norm (s : ℝ) : ‖ray s‖=1 := normalized (rawRay_ne s)

theorem ray_inner (s t : ℝ) : ⟪ray s,transverse t⟫ = ‖rawRay s‖⁻¹*(s-t) := by
  rw [ray, real_inner_smul_left]
  congr 1
  simp [rawRay,transverse,PiLp.inner_apply,Fin.sum_univ_two,sub_eq_add_neg,add_comm]

theorem projection_test (T : Tensor m n) (v : Vec n) (hv : ‖v‖=1) (s t : ℝ) :
    projection T (ray s) v (transverse t ⊗ₜ[ℝ] v)=
      (‖rawRay s‖⁻¹*(s-t)) • T (ray s ⊗ₜ[ℝ] v) := by
  rw [projection,pure_apply,TensorProduct.inner_tmul,ray_inner,real_inner_self_eq_norm_sq,hv,
    one_pow,mul_one]

theorem nearest_family (hn : 2≤n) (hm : n≤m) (h : GlobalMinimum T) :
    ∃ P : ℝ → Tensor m n, Function.Injective P ∧ ∀ s, Nearest T (P s) := by
  obtain ⟨v,hv,allv⟩ := common_contact_factor hn hm h
  have hn' : 0<n := by omega
  refine ⟨fun s => projection T (ray s) v,?_,fun s => nearest_projection hn' (allv _ (ray_norm s))⟩
  intro s t eq
  have he := DFunLike.congr_fun eq (transverse t ⊗ₜ[ℝ] v)
  change projection T (ray s) v _ = projection T (ray t) v _ at he
  rw [projection_test T v hv,projection_test T v hv,sub_self,mul_zero,zero_smul] at he
  have hp : T (ray s ⊗ₜ[ℝ] v)≠0 := norm_pos_iff.mp
    (((allv _ (ray_norm s)).2.2).trans_gt (spectral_pos hn' h.1))
  have hz := (smul_eq_zero.mp he).resolve_right hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (inv_ne_zero (norm_ne_zero_iff.mpr (rawRay_ne s))))

theorem unit_distance (hn : 0<n) {Z : Tensor m n} (unit : frobenius T=1)
    (nearest : Nearest T Z) :
    frobenius (T-Z)^2=1-(spectral T)^2 := by
  rw [frobenius_sq,(nearest_iff_energy hn nearest.1).mp nearest,←frobenius_sq T,unit,one_pow]

end
end StructureCompetition.BinaryMode
