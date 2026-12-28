module

public import StructureCompetition.BinaryMode.PolarRow

/-! One extra row saturates every product above a given second input. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ} {T : Tensor m n} {v : Vec n} {b : OrthonormalBasis (Fin 2) ℝ (Vec 2)}

def remaining (T : Tensor m n) (b : OrthonormalBasis (Fin 2) ℝ (Vec 2)) (v : Vec n) :=
  (spectral T)^2-‖pencil T (b 1) v‖^2

theorem remaining_nonneg (h : Contact T (b 0) v) : 0≤remaining T b v :=
  deficit_nonneg T (b.orthonormal.1 1) h.2.1

theorem axis_gap (h : Contact T (b 0) v) (x : Vec 2) :
    (spectral T)^2 * ‖x‖^2 - ‖pencil T x v‖^2 = ⟪b 1,x⟫^2*remaining T b v := by
  let A := (pencil T).flip v
  have bound (u : Vec 2) : ‖A u‖^2 ≤ (spectral T)^2*‖u‖^2 := by
    have hb := slice_bound T u v
    rw [h.2.1,one_pow,mul_one] at hb
    exact hb
  refine defect_formula b 1 bound ?_ x
  intro i hi
  have he : i=0 := by omega
  rw [he]
  exact congrArg (fun r : ℝ => r^2) h.2.2

theorem mixed_on_axis (h : Contact T (b 0) v) (x : Vec 2) :
    mixedRow T b v (x ⊗ₜ[ℝ] v)=⟪b 1,x⟫ * remaining T b v := by
  have hi : ⟪pencil T (b 1) v,pencil T x v⟫ =
      ⟪b 1,x⟫*‖pencil T (b 1) v‖^2 := by
    conv_lhs => rw [binary_frame b x,map_add,map_smul,map_smul]
    change ⟪pencil T (b 1) v,⟪b 0,x⟫ • pencil T (b 0) v + ⟪b 1,x⟫ • pencil T (b 1) v⟫ = _
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm (pencil T (b 0) v) (pencil T (b 1) v),contact_inner_second h,
      real_inner_self_eq_norm_sq, mul_zero,zero_add]
  rw [mixedRow_apply,hi,contact_inner_second h,real_inner_self_eq_norm_sq,h.2.1,remaining]
  ring

theorem mixed_bound (h : Contact T (b 0) v) (x : Vec 2) (y : Vec n) :
    (mixedRow T b v (x ⊗ₜ[ℝ] y))^2 ≤ remaining T b v *
      ((spectral T)^2*‖x‖^2*‖y‖^2-‖pencil T x y‖^2) := by
  have away (z : Vec 2) (hz : ⟪b 1,z⟫≠0) :
      (mixedRow T b v (z ⊗ₜ[ℝ] y))^2 ≤ remaining T b v *
        ((spectral T)^2*‖z‖^2*‖y‖^2-‖pencil T z y‖^2) := by
    have hint := deficit_cauchy (spectral_product_bound T) z v y
    rw [mixed_factor h,h.2.1,one_pow,mul_one,axis_gap h,mul_pow,mul_assoc] at hint
    exact le_of_mul_le_mul_left hint (sq_pos_of_ne_zero hz)
  by_cases hx : ⟪b 1,x⟫≠0
  · exact away x hx
  have he := not_ne_iff.mp hx
  let z := fun t : ℝ => x+t • b 1
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ),
      (mixedRow T b v (z t ⊗ₜ[ℝ] y))^2 ≤ remaining T b v *
        ((spectral T)^2*‖z t‖^2*‖y‖^2-‖pencil T (z t) y‖^2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine away _ ?_
    unfold z
    rw [inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,b.orthonormal.1,one_pow,mul_one,he,zero_add]
    exact (show 0<t from ht).ne'
  let l := fun t => (mixedRow T b v (z t ⊗ₜ[ℝ] y))^2
  let r := fun t => remaining T b v *
        ((spectral T)^2*‖z t‖^2*‖y‖^2-‖pencil T (z t) y‖^2)
  have hl : Continuous l := by unfold l z; fun_prop
  have hr : Continuous r := by unfold r z; fun_prop
  have he' : l 0 ≤ r 0 := le_of_tendsto_of_tendsto
    (hl.continuousWithinAt) (hr.continuousWithinAt) ev
  simpa only [l,r,z,zero_smul,add_zero] using he'

end
end StructureCompetition.BinaryMode
