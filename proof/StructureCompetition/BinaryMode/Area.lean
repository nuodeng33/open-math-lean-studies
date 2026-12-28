module

public import StructureCompetition.BinaryMode.TieScalar

/-! The alternating area test rules out two independent null directions. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m k n : ℕ} {T : Tensor m n} {D : Tensor k n}

def area (b : BinaryFrame) (v w : Vec n) : Domain n →L[ℝ] Domain n :=
  (innerSL ℝ (b 0 ⊗ₜ[ℝ] v)).smulRight (b 1 ⊗ₜ[ℝ] w) -
  (innerSL ℝ (b 0 ⊗ₜ[ℝ] w)).smulRight (b 1 ⊗ₜ[ℝ] v)

theorem area_apply (b : BinaryFrame) (v w : Vec n) (z : Domain n) :
    area b v w z = ⟪b 0 ⊗ₜ[ℝ] v,z⟫ • (b 1 ⊗ₜ[ℝ] w) -
      ⟪b 0 ⊗ₜ[ℝ] w,z⟫ • (b 1 ⊗ₜ[ℝ] v) := rfl

theorem area_null (b : BinaryFrame) (v w : Vec n) : NullProduct (area b v w) := by
  intro x y
  rw [area_apply,dsub,domain_inner_smul,domain_inner_smul]
  simp only [TensorProduct.inner_tmul]
  ring

def selfArea (b : BinaryFrame) (v w : Vec n) :=
  area b v w + ContinuousLinearMap.adjoint (area b v w)

theorem area_symmetric (b : BinaryFrame) (v w : Vec n) :
    SymmetricOp (selfArea b v w) := by
  intro x y
  let A := area b v w
  have ha : ⟪A x,y⟫=⟪x,row A y⟫ := (inner_row A y x).symm
  have hb : ⟪row A x,y⟫=⟪x,A y⟫ := row_inner A x y
  change ⟪A x+row A x,y⟫=⟪x,A y+row A y⟫
  have he : ⟪x,A y+row A y⟫=⟪x,A y⟫+⟪x,row A y⟫ := inner_add_right _ _ _
  rw [dadd,he,ha,hb,add_comm]

theorem selfArea_diag (b : BinaryFrame) (v w : Vec n) (x : Domain n) :
    ⟪x,selfArea b v w x⟫=2*⟪x,area b v w x⟫ := by
  let A := area b v w
  have ha : ⟪row A x,x⟫=⟪x,A x⟫ := row_inner A x x
  change ⟪x,A x+row A x⟫=2*⟪x,A x⟫
  rw [dcomm,dadd,ha,dcomm (A x),two_mul]

theorem area_supported (hw : Whole T D) (b : BinaryFrame) {v w : Vec n}
    (hv : upperBlock b (offset T D) v=0) (hw' : upperBlock b (offset T D) w=0) :
    Supported T D (selfArea b v w) := by
  refine ⟨area_symmetric b v w,?_,?_⟩
  · intro x y
    rw [dcomm,selfArea_diag,dcomm,area_null,mul_zero]
  let L := offset T D
  let A := area b v w
  have hA (z) : L (A z)=0 := by
    unfold L A
    rw [area_apply,map_sub,map_smul,map_smul,block_one b (offset_symm T D) (offset_null hw),
      block_one b (offset_symm T D) (offset_null hw),hv,hw',tmul_zero,smul_zero,
      smul_zero,sub_zero]
  have hB (z) : A (L z)=0 := by
    have he {u : Vec n} (hu : upperBlock b L u=0) : ⟪b 0 ⊗ₜ[ℝ] u,L z⟫=0 := by
      have hc : L (b 0 ⊗ₜ[ℝ] u) =0 := by
        rw [block_zero b (offset_symm T D) (offset_null hw),hu,tmul_zero,neg_zero]
      exact (offset_symm T D _ _).symm.trans (by
        change ⟪L (b 0 ⊗ₜ[ℝ] u),z⟫=0
        rw [hc]
        exact inner_zero_left _)
    rw [show A=area b v w from rfl,area_apply,he hv,he hw',zero_smul,zero_smul,sub_self]
  intro z
  have hL : L (row A z)=0 := by
    apply ext_inner_right ℝ
    intro q
    have e : ⟪L (row A z),q⟫=⟪z,A (L q)⟫ :=
      (offset_symm T D _ _).trans (row_inner A z _)
    rw [hB] at e
    simpa using e
  change L (A z+row A z)=0
  rw [map_add,hA,hL,zero_add]

theorem kernel_orthogonal_zero (hn : 0<n) (hm : n≤m) (hw : Whole T D)
    (h : ThirdOrder T) (hd : D≠0) (b : BinaryFrame)
    {v w : Vec n} (hv : upperBlock b (offset T D) v=0)
    (hw' : upperBlock b (offset T D) w=0) (h₁ : ‖v‖=1) (ho : ⟪v,w⟫=0) :
    w=0 := by
  obtain ⟨a,ha⟩ := tie_scalar hn hm hw h hd (area_supported hw b hv hw')
  let x := b 0 ⊗ₜ[ℝ] v
  let y := b 1 ⊗ₜ[ℝ] w
  have hx : offset T D x=0 := by
    unfold x
    rw [block_zero b (offset_symm T D) (offset_null hw),hv,tmul_zero,neg_zero]
  have hy : offset T D y=0 := by
    unfold y
    rw [block_one b (offset_symm T D) (offset_null hw),hw',tmul_zero]
  have vx := ha x hx
  have he : a=0 := by
    have ha' : ⟪x,selfArea b v w x⟫=0 := by
      rw [selfArea_diag,(dcomm x (area b v w x)).trans (area_null b v w (b 0) v),mul_zero]
    have hn' : ‖x‖=1 := by simp [x,h₁]
    rw [ha',hn',one_pow,mul_one] at vx
    exact vx.symm
  have hxy := ha (x+y) (by rw [map_add,hx,hy,add_zero])
  have dadd' (u v w : Domain n) : ⟪u,v+w⟫=⟪u,v⟫+⟪u,w⟫ := inner_add_right u v w
  have be : ⟪b 0,b 1⟫=0 := b.orthonormal.2 (by decide)
  have hwv : ⟪w,v⟫=0 := (real_inner_comm v w).trans ho
  have hi : area b v w (x+y)=y := by
    unfold x y
    rw [area_apply,dadd',dadd']
    simp only [TensorProduct.inner_tmul,be,hwv,real_inner_self_eq_norm_sq,
      OrthonormalBasis.norm_eq_one,h₁,one_pow,zero_mul,mul_zero,add_zero,
      mul_one,one_smul,zero_smul,sub_zero]
  rw [he,zero_mul,selfArea_diag,hi,dadd,domain_inner_sq] at hxy
  unfold x y at hxy
  rw [TensorProduct.inner_tmul,be,zero_mul,zero_add,TensorProduct.norm_tmul,
    b.orthonormal.1,one_mul] at hxy
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hxy).resolve_left (by norm_num)))

theorem kernel_line (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    (hd : D≠0) (b : BinaryFrame) {v : Vec n} (hv : upperBlock b (offset T D) v=0)
    (h₁ : ‖v‖=1) {w : Vec n} (hw' : upperBlock b (offset T D) w=0) :
    w=⟪v,w⟫ • v := by
  apply sub_eq_zero.mp
  apply kernel_orthogonal_zero hn hm hw h hd b hv _ h₁
  · rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,h₁,one_pow,mul_one,
      sub_self]
  · rw [map_sub,map_smul,hv,hw',smul_zero,sub_zero]

end
end StructureCompetition.BinaryMode
