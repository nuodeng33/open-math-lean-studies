module

public import StructureCompetition.BinaryMode.Gram

/-! Every symmetric product-null operator has a skew off-diagonal block in each binary frame. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {n : ℕ} {L : Domain n →L[ℝ] Domain n}

abbrev BinaryFrame := OrthonormalBasis (Fin 2) ℝ (Vec 2)

theorem dcomm (x y : Domain n) : ⟪x,y⟫=⟪y,x⟫ := real_inner_comm y x

theorem dadd (x y z : Domain n) : ⟪x+y,z⟫=⟪x,z⟫+⟪y,z⟫ := inner_add_left x y z

theorem dsub (x y z : Domain n) : ⟪x-y,z⟫=⟪x,z⟫-⟪y,z⟫ := inner_sub_left x y z

theorem dsmul_right (x y : Domain n) (r : ℝ) : ⟪x,r • y⟫=r*⟪x,y⟫ :=
  real_inner_smul_right x y r

theorem dpolar (h : SymmetricOp L) (z w : Domain n) :
    ⟪L (z+w),z+w⟫=⟪L z,z⟫ + 2*⟪L z,w⟫ + ⟪L w,w⟫ := by
  have e : ⟪L w,z⟫=⟪L z,w⟫ := (h w z).trans (dcomm w (L z))
  rw [map_add,dcomm,dadd,dcomm z,dcomm w,dadd,dadd,e]
  ring

theorem same_leg_zero (h : SymmetricOp L) (hp : NullProduct L)
    (x : Vec 2) (v w : Vec n) : ⟪L (x ⊗ₜ[ℝ] v),x ⊗ₜ[ℝ] w⟫=0 := by
  have e := hp x (v+w)
  rw [tmul_add,dpolar h,hp,hp] at e
  linarith only [e]

theorem same_vector_zero (h : SymmetricOp L) (hp : NullProduct L)
    (x y : Vec 2) (v : Vec n) : ⟪L (x ⊗ₜ[ℝ] v),y ⊗ₜ[ℝ] v⟫=0 := by
  have e := hp (x+y) v
  rw [add_tmul,dpolar h,hp,hp] at e
  linarith only [e]

def upperBlock (b : BinaryFrame) (L : Domain n →L[ℝ] Domain n) : Vec n →L[ℝ] Vec n :=
  (part n (b 0)).comp (L.comp (leg n (b 1)))

theorem upperBlock_inner (b : BinaryFrame) (L : Domain n →L[ℝ] Domain n) (v w : Vec n) :
    ⟪upperBlock b L v,w⟫=⟪L (b 1 ⊗ₜ[ℝ] v),b 0 ⊗ₜ[ℝ] w⟫ :=
  part_inner _ _ _

def Alternating (K : Vec n →L[ℝ] Vec n) : Prop := ∀ v, ⟪K v,v⟫=0

theorem upperBlock_alt (b : BinaryFrame) (h : SymmetricOp L) (hp : NullProduct L) :
    Alternating (upperBlock b L) := by
  intro v
  rw [upperBlock_inner,same_vector_zero h hp]

theorem skew_of_alt {K : Vec n →L[ℝ] Vec n} (ha : Alternating K) (x y : Vec n) :
    ⟪K x,y⟫ = -⟪x,K y⟫ := by
  have h := ha (x+y)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,ha,ha,real_inner_comm x (K y)] at h
  linarith only [h]

theorem same_leg_part (h : SymmetricOp L) (hp : NullProduct L)
    (x : Vec 2) (v : Vec n) : part n x (L (x ⊗ₜ[ℝ] v))=0 := by
  apply ext_inner_right ℝ
  intro w
  rw [part_inner,same_leg_zero h hp,inner_zero_left]

theorem block_one (b : BinaryFrame) (h : SymmetricOp L) (hp : NullProduct L) (v : Vec n) :
    L (b 1 ⊗ₜ[ℝ] v)=b 0 ⊗ₜ[ℝ] upperBlock b L v := by
  conv_lhs => rw [split_domain b (L (b 1 ⊗ₜ[ℝ] v)),same_leg_part h hp,tmul_zero,add_zero]
  rfl

theorem block_zero (b : BinaryFrame) (h : SymmetricOp L) (hp : NullProduct L) (v : Vec n) :
    L (b 0 ⊗ₜ[ℝ] v)=-(b 1 ⊗ₜ[ℝ] upperBlock b L v) := by
  have e : part n (b 1) (L (b 0 ⊗ₜ[ℝ] v)) = -(upperBlock b L v) := by
    apply ext_inner_right ℝ
    intro w
    have hh : ⟪L (b 0 ⊗ₜ[ℝ] v), b 1 ⊗ₜ[ℝ] w⟫=
        ⟪L (b 1 ⊗ₜ[ℝ] w), b 0 ⊗ₜ[ℝ] v⟫ := (h _ _).trans (dcomm _ _)
    rw [part_inner,hh,←upperBlock_inner,inner_neg_left,skew_of_alt (upperBlock_alt b h hp) w v,
      real_inner_comm (upperBlock b L v) w]
  conv_lhs => rw [split_domain b (L (b 0 ⊗ₜ[ℝ] v)),same_leg_part h hp,tmul_zero,zero_add,e,tmul_neg]

theorem cube_null (h : SymmetricOp L) (hp : NullProduct L) (x : Vec 2) (y : Vec n) :
    ⟪L (L (L (x ⊗ₜ[ℝ] y))),x ⊗ₜ[ℝ] y⟫=0 := by
  by_cases hx : x=0
  · subst x
    rw [zero_tmul,map_zero,map_zero,map_zero]
    exact inner_zero_left _
  obtain ⟨b,hb⟩ := basis_at (finrank_vec 2) 0 (normalized hx)
  have he : x = ‖x‖ • b 0 := by
    rw [hb,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
  conv =>
    lhs
    rw [he,←smul_tmul',map_smul,map_smul,map_smul,
      block_zero b h hp,map_neg,block_one b h hp,map_neg,block_zero b h hp,neg_neg,
      domain_inner_smul,dsmul_right,TensorProduct.inner_tmul,
      b.orthonormal.2 (by decide : (1:Fin 2)≠0)]
  ring

end
end StructureCompetition.BinaryMode
