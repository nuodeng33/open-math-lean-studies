module

public import StructureCompetition.BinaryMode.Tangent

/-! A cubic first variation forces the omitted block to be a partial isometry. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k : ℕ} {T : Tensor m n} {D : Tensor k n}

def squeeze (L : Domain n →L[ℝ] Domain n) := L - L.comp L

theorem squeeze_apply (L : Domain n →L[ℝ] Domain n) (z : Domain n) :
    squeeze L z = L z-L (L z) := rfl

theorem squeeze_silent (hw : Whole T D) : Silent T D (squeeze (offset T D)) := by
  intro x y
  let L := offset T D
  let z := x ⊗ₜ[ℝ] y
  have e := offset_inner_domain T D z (squeeze L z)
  have hs : SymmetricOp L := offset_symm _ _
  have hp : NullProduct L := offset_null hw
  have a : ⟪L z,L (L z)⟫=0 := (hs z (L (L z))).trans
    ((dcomm _ _).trans (cube_null hs hp x y))
  have b : ⟪L z,z⟫=0 := hp _ _
  have c : ⟪L z,L z⟫=⟪z,L (L z)⟫ := hs z (L z)
  have he : ⟪L z,squeeze L z⟫+⟪z,squeeze L z⟫=0 := by
    rw [squeeze_apply,dcomm (L z),dcomm z,dsub,dsub,b,dcomm (L (L z)) z,
      dcomm (L (L z)) (L z),a,c]
    ring
  change ⟪T z,T (squeeze L z)⟫+⟪D z,D (squeeze L z)⟫=0
  change ⟪offset T D z,_⟫+_=0 at he
  rw [e] at he
  linarith only [he]

theorem squeeze_moment_zero (hn : 0<n) (hw : Whole T D) (h : ThirdOrder T) :
    moment D (squeeze (offset T D))=0 := by
  have hc : Controls T D T := fun z => le_add_of_nonneg_right (sq_nonneg _)
  have hz := silent_total (squeeze_silent hw)
  rwa [silent_maximum hn hw hc (squeeze_silent hw) h,zero_add] at hz

theorem offset_D (hn : 0<n) (hw : Whole T D) (h : ThirdOrder T) (z : Domain n) :
    D (offset T D z)=D (row D (D z))-D z := by
  rw [offset_apply,map_sub,map_add,killed_T hn hw h,zero_add]

theorem squeeze_inner (hn : 0<n) (hw : Whole T D) (h : ThirdOrder T) (z : Domain n) :
    ⟪D z,D (squeeze (offset T D) z)⟫ =
      ‖row D (D z)‖^2-‖D z‖^2-‖D (offset T D z)‖^2 := by
  let L := offset T D
  have he : ⟪D z,D (L z)⟫=‖row D (D z)‖^2-‖D z‖^2 := by
    rw [show D (L z)=_ from offset_D hn hw h z,inner_sub_right,←row_inner,
      domain_inner_sq,real_inner_self_eq_norm_sq]
  have ht : ⟪D z,D (L (L z))⟫=‖D (L z)‖^2 := by
    rw [show D (L (L z))=_ from offset_D hn hw h (L z),
      inner_sub_right,←row_inner,inner_row,←inner_sub_left,
      ←offset_D hn hw h z,real_inner_self_eq_norm_sq]
  change ⟪D z,D (squeeze L z)⟫ = _
  rw [squeeze_apply,map_sub,inner_sub_right,he,ht]

theorem omitted_fixed (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    (z : Domain n) : D (offset T D z)=0 := by
  let L := offset T D
  let b := stdOrthonormalBasis ℝ (Domain n)
  have hz := squeeze_moment_zero hn hw h
  rw [moment_basis D _ b] at hz
  have le (i) (_ : i ∈ Finset.univ) : ⟪D (b i),D (squeeze L (b i))⟫ ≤ 0 := by
    unfold L
    rw [squeeze_inner hn hw h]
    exact sub_nonpos.mpr ((sub_nonpos.mpr (hidden_bound hn hm hw h _)).trans (sq_nonneg _))
  have he : ∀ i, D (L (b i))=0 := by
    intro i
    have eq := (Finset.sum_eq_zero_iff_of_nonpos le).mp hz i (Finset.mem_univ _)
    unfold L at *
    rw [squeeze_inner hn hw h] at eq
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    exact le_antisymm (by linarith only [eq,hidden_bound hn hm hw h (D (b i))]) (sq_nonneg _)
  change D (L z)=0
  rw [←b.sum_repr z,map_sum,map_sum]
  exact Finset.sum_eq_zero (fun i _ => by rw [map_smul,map_smul,he,smul_zero])

end
end StructureCompetition.BinaryMode
