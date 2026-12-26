module

public import StructureCompetition.BinaryMode.Even

/-! An explicit odd-dimensional representative with precisely one missing product direction. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {n d : ℕ}

abbrev OddModel (d : ℕ) := Pair (Doubled d) ℝ

def oddAxis (d : ℕ) : OddModel d := WithLp.toLp 2 (0, (1:ℝ))

def oddTurn (d : ℕ) : OddModel d →ₗ[ℝ] OddModel d :=
  (includeFirst (Doubled d) ℝ).toLinearMap.comp
    ((quarterTurn d).toLinearMap.comp (WithLp.fstL 2 ℝ (Doubled d) ℝ).toLinearMap)

theorem oddTurn_orthogonal (v : OddModel d) : ⟪v,oddTurn d v⟫ = 0 := by
  change ⟪v.fst,quarterTurn d v.fst⟫ + ⟪v.snd,(0:ℝ)⟫=0
  rw [quarterTurn_orthogonal,inner_zero_right,add_zero]

theorem oddTurn_sq (v : OddModel d) :
    ‖oddTurn d v‖^2 = ‖v‖^2 - ⟪oddAxis d,v⟫^2 := by
  change ‖includeFirst (Doubled d) ℝ (quarterTurn d v.fst)‖^2 = _
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map,WithLp.prod_norm_sq_eq_of_L2 v]
  change ‖v.fst‖^2 = ‖v.fst‖^2 + ‖v.snd‖^2 -
    (⟪(0:Doubled d),v.fst⟫ + ⟪(1:ℝ),v.snd⟫)^2
  simp [Real.norm_eq_abs]

def oddIso (h : n = 2*d+1) : Vec n ≃ₗᵢ[ℝ] OddModel d :=
  isoOfDim (by rw [finrank_vec,dim_pair,dim_pair,finrank_vec,Module.finrank_self,two_mul] at *; exact h)

def oddSlice (h : n = 2*d+1) : Vec n →ₗ[ℝ] Vec n :=
  let e := oddIso h
  e.symm.toLinearEquiv.toLinearMap.comp ((oddTurn d).comp e.toLinearEquiv.toLinearMap)

def oddTensor (h : n = 2*d+1) : Tensor n n :=
  combine LinearMap.id (oddSlice h)

def axis (h : n = 2*d+1) : Vec n := (oddIso h).symm (oddAxis d)

theorem axis_unit (h : n = 2*d+1) : ‖axis h‖=1 := by
  rw [axis,LinearIsometryEquiv.norm_map]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [oddAxis]

theorem oddSlice_orthogonal (h : n = 2*d+1) (y : Vec n) : ⟪y,oddSlice h y⟫=0 := by
  let e := oddIso h
  change ⟪y,e.symm (oddTurn d (e y))⟫=0
  rw [←e.inner_map_map,LinearIsometryEquiv.apply_symm_apply]
  exact oddTurn_orthogonal _

theorem oddSlice_sq (h : n = 2*d+1) (y : Vec n) :
    ‖oddSlice h y‖^2 = ‖y‖^2 - ⟪axis h,y⟫^2 := by
  let e := oddIso h
  change ‖e.symm (oddTurn d (e y))‖^2 = ‖y‖^2 - ⟪e.symm (oddAxis d),y⟫^2
  rw [LinearIsometryEquiv.norm_map,oddTurn_sq,LinearIsometryEquiv.norm_map,←e.inner_map_map,
    LinearIsometryEquiv.apply_symm_apply]

theorem oddTensor_sq (h : n=2*d+1) (x : Vec 2) (y : Vec n) :
    ‖oddTensor h (x ⊗ₜ[ℝ] y)‖^2 =
      ‖x‖^2 * ‖y‖^2 - (x 1*⟪axis h,y⟫)^2 := by
  rw [oddTensor,combine_sq _ _ _ _ (oddSlice_orthogonal h y),
    LinearMap.id_apply,oddSlice_sq,binary_sq]
  ring

end
end StructureCompetition.BinaryMode
