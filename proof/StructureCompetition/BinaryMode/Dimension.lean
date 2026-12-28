module

public import StructureCompetition.BinaryMode.Legs

/-! A dimension argument bounding every omitted row by one, without sorted singular values. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k : ℕ} {T : Tensor m n} {D : Tensor k n}

section Estimate
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem two_rows (A : E →L[ℝ] F) (B : E →L[ℝ] G) (u : F) (v : G)
    (orth : ⟪row A u,row B v⟫=0)
    (z : E) (hz : z=row A u+row B v)
    (eq : ‖A z‖^2+‖B z‖^2=‖z‖^2) :
    ‖row A u‖^2+‖row B v‖^2≤‖u‖^2+‖v‖^2 := by
  have hnorm : ‖z‖^2=‖row A u‖^2+‖row B v‖^2 := by
    rw [hz,norm_add_sq_real,orth,mul_zero,add_zero]
  have hi : ‖z‖^2=⟪u,A z⟫+⟪v,B z⟫ := by
    rw [←row_inner,←row_inner,←inner_add_left,←hz,real_inner_self_eq_norm_sq]
  have hA := sq_nonneg (‖u-A z‖)
  have hB := sq_nonneg (‖v-B z‖)
  rw [norm_sub_sq_real] at hA hB
  linarith only [hnorm,hi,eq,hA,hB]

end Estimate

theorem nonzero_leg {z : Domain n} (h : z≠0) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ (Vec 2), part n (b 0) z≠0 := by
  let b := standard 2
  by_cases he : part n (b 0) z=0
  · obtain ⟨a,ha⟩ := basis_at (finrank_vec 2) 0 (b.orthonormal.1 1)
    refine ⟨a,fun hz => h ?_⟩
    rw [ha] at hz
    rw [split_domain b z,he,hz,tmul_zero,tmul_zero,add_zero]
  exact ⟨b,he⟩

theorem balanced_row (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    {v : Vec k} (hv : ‖v‖=1) (hnv : row D v≠0) :
    ∃ u : Vec m, ‖u‖=1 ∧ ∃ c : ℝ, ‖row T u‖^2 + c^2*‖row D v‖^2 ≤ 1+c^2 := by
  obtain ⟨b,hb⟩ := nonzero_leg hnv
  let A := (part n (b 0)).toLinearMap.comp (ContinuousLinearMap.adjoint T).toLinearMap
  let L : Vec m × ℝ →ₗ[ℝ] Vec n :=
    A.coprod (LinearMap.toSpanSingleton ℝ _ (part n (b 0) (row D v)))
  have hd : finrank ℝ (Vec n) < finrank ℝ (Vec m × ℝ) := by
    rw [finrank_prod,finrank_vec,finrank_vec,Module.finrank_self]
    omega
  obtain ⟨⟨u,c⟩,hl,ne⟩ := (LinearMap.ker L).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt hd)
  change part n (b 0) (row T u)+c • part n (b 0) (row D v)=0 at hl
  have hu : u≠0 := by
    intro hu
    rw [hu,show row T 0=0 from map_zero _,map_zero,zero_add] at hl
    exact ne (Prod.ext hu ((smul_eq_zero.mp hl).resolve_right hb))
  let z := row T u+row D (c • v)
  have hz : part n (b 0) z=0 := by
    unfold z
    rw [row_smul,map_add,map_smul,hl]
  have he : z=b 1 ⊗ₜ[ℝ] part n (b 1) z := by
    conv_lhs => rw [split_domain b z,hz,tmul_zero,zero_add]
  have hp : ‖T z‖^2+‖D z‖^2=‖z‖^2 := by
    rw [he,hw,TensorProduct.norm_tmul,mul_pow]
  have hle := two_rows T D u (c • v) (row_orthogonal hn hw h _ _) z rfl hp
  refine ⟨_,normalized hu,‖u‖⁻¹*c,?_⟩
  rw [row_smul,norm_smul,norm_smul,hv,mul_one,mul_pow,
    Real.norm_eq_abs,sq_abs] at hle
  rw [row_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow]
  have hp' := mul_le_mul_of_nonneg_left hle (sq_nonneg (‖u‖⁻¹))
  have hone : ‖u‖⁻¹^2 * ‖u‖^2=1 := by rw [←mul_pow,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu),one_pow]
  linarith only [hone,hp']

theorem hidden_unit_bound (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    {v : Vec k} (hv : ‖v‖=1) : ‖row D v‖^2 ≤ 1 := by
  by_cases hz : row D v=0
  · simp [hz]
  obtain ⟨u,hu,c,hc⟩ := balanced_row hn hm hw h hv hz
  have hi := (row_order hn hw h hu hv).2
  by_contra! gt
  linarith only [hi,hc,gt,mul_nonneg (sq_nonneg c) (sub_nonneg.mpr gt.le)]

theorem hidden_bound (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    (v : Vec k) : ‖row D v‖^2 ≤ ‖v‖^2 := by
  by_cases hz : v=0
  · simp [hz,show row D 0=0 from map_zero _]
  have hb := hidden_unit_bound hn hm hw h (normalized hz)
  rw [row_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
    inv_mul_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)),mul_one] at hb
  exact hb

theorem tie_exists (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    {v : Vec k} (hv : ‖v‖=1) (he : ‖row D v‖^2=1) :
    ∃ u : Vec m, ‖u‖=1 ∧ ‖row T u‖^2=1 := by
  have hnv : row D v ≠ 0 := by intro hz; simp [hz] at he
  obtain ⟨u,hu,c,hc⟩ := balanced_row hn hm hw h hv hnv
  rw [he,mul_one] at hc
  exact ⟨u,hu,by linarith only [(row_order hn hw h hu hv).2,he,hc]⟩

end
end StructureCompetition.BinaryMode
