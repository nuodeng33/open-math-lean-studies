module

public import SurvivorFixed
public import SaddleAvoidance
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! At a limit of persistent rows, the derivative is the identity plus
one half of each fixed linear action. The common test direction puts
a unit in each readout and in each intercept, zero in the other coordinates.
It has strictly positive excess Rayleigh quotient for any nonempty mask. -/
noncomputable section
open Filter Set
open scoped Topology RealInnerProductSpace
namespace MAIS.CoinLine
open Chamber
variable {L m : ℕ} {η : ℝ} {T : ℕ → Net m} {S : Net m}
    {K : Pattern m (Fin L)}

abbrev Flat (m : ℕ) := EuclideanSpace ℝ (Fin m × Fin 4)

def coords (m : ℕ) : Net m ≃L[ℝ] Flat m :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun S => WithLp.toLp 2 (fun p : Fin m × Fin 4 =>
      ![(S p.1).1,(S p.1).2.1,(S p.1).2.2.1,(S p.1).2.2.2] p.2)
    invFun := fun x j => (x (j,0),x (j,1),x (j,2),x (j,3))
    left_inv := by intro S; rfl
    right_inv := by
      intro x
      ext ⟨j,k⟩
      fin_cases k <;> rfl
    map_add' := by
      intro S T
      ext ⟨j,k⟩
      fin_cases k <;> rfl
    map_smul' := by
      intro c S
      ext ⟨j,k⟩
      fin_cases k <;> rfl }

def dotRow (v w : ℝ × Hidden) : ℝ :=
  v.1 * w.1 + v.2.1 * w.2.1 + v.2.2.1 * w.2.2.1 + v.2.2.2 * w.2.2.2

theorem coords_inner (U V : Net m) :
    ⟪coords m U,coords m V⟫ = ∑ j, dotRow (U j) (V j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp [Fin.sum_univ_succ, coords, dotRow,RCLike.inner_apply]
  ring

def block (η : ℝ) (K : Pattern m (Fin L)) :=
  action train (fun _ => 1) (fun _ => 1 / (L : ℝ)) η K

def jac (η : ℝ) (K : Pattern m (Fin L)) : Net m →L[ℝ] Net m :=
  ContinuousLinearMap.id ℝ _ + ∑ i, (2 : ℝ)⁻¹ • block η K i

theorem block_null (hn : nullRows K S) (i : Fin L) : block η K i S = 0 := by
  funext j
  unfold block
  rw [action_apply]
  by_cases h : i ∈ K j
  · have ⟨a,b⟩ := hn j i h
    unfold z at b
    simp [h,a,b]
  · simp [h]

theorem margin_null (hn : nullRows K S) (i : Fin L) :
    margin train (fun _ => 1) K i S = 0 := by
  unfold margin
  rw [one_mul]
  apply Finset.sum_eq_zero
  intro j _
  split
  · next h => rw [(hn j i h).1,zero_mul]
  · rfl

theorem jac_spec (hn : nullRows K S) :
    HasStrictFDerivAt (pureMap L η K) (jac η K) S := by
  have he : fderiv ℝ (pureMap L η K) S = jac η K := by
    unfold pureMap extension jac
    rw [Smooth.batch_deriv (margin_analytic _ _ _)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(Smooth.kick_hasFDeriv (margin_analytic _ _ _ i S (mem_univ _)).differentiableAt _).fderiv,
      margin_null hn i]
    change Smooth.residual 0 • block η K i + _ = _
    have hb := block_null (η := η) hn i
    unfold block at hb
    simp only [hb]
    norm_num [Smooth.residual,block]
  rw [← he]
  exact (pure_analytic L η K S (mem_univ _)).hasStrictFDerivAt

theorem block_symm (i : Fin L) (U V : Net m) :
    ⟪coords m (block η K i U),coords m V⟫ =
      ⟪coords m U,coords m (block η K i V)⟫ := by
  rw [coords_inner,coords_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold block
  rw [action_apply,action_apply]
  by_cases h : i ∈ K j <;> simp [h,dotRow,gate]
  ring

theorem jac_symm (U V : Net m) :
    ⟪coords m (jac η K U),coords m V⟫ =
      ⟪coords m U,coords m (jac η K V)⟫ := by
  simp only [jac,ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, map_add,map_sum,map_smul,inner_add_left,inner_add_right,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,block_symm]

def witness (m : ℕ) : Net m := fun _ => (1,1,0,0)

theorem block_test (i : Fin L) (j : Fin m) :
    dotRow (witness m j) (block η K i (witness m) j) =
    if i ∈ K j then 2 * (η / (L : ℝ)) else 0 := by
  unfold block
  rw [action_apply]
  by_cases h : i ∈ K j <;> simp [witness,h,dotRow,gate,div_eq_mul_inv]
  ring

theorem jac_large (hη : 0 < η) (h : ∃ j i, i ∈ K j) :
    ⟪coords m (witness m),coords m (witness m)⟫ <
    ⟪coords m (witness m),coords m (jac η K (witness m))⟫ := by
  obtain ⟨j,i,hi⟩ := h
  simp only [jac,ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,map_add,map_sum,map_smul,
    inner_add_right,inner_sum,real_inner_smul_right,lt_add_iff_pos_right]
  have hL := Lpos i
  simp only [coords_inner,block_test]
  apply Finset.sum_pos' _ ⟨i,Finset.mem_univ _,?_⟩
  · exact fun _ _ => mul_nonneg (by norm_num)
      (Finset.sum_nonneg (fun _ _ => by split <;> positivity))
  · apply mul_pos (by norm_num)
    exact Finset.sum_pos' (fun _ _ => by split <;> positivity)
      ⟨j,Finset.mem_univ _,by rw [if_pos hi]; positivity⟩

def flatMap (L : ℕ) (η : ℝ) (K : Pattern m (Fin L)) (x : Flat m) : Flat m :=
  coords m (pureMap L η K ((coords m).symm x))

theorem unstable_limit (hn : nullRows K S) (hη : 0 < η) (h : ∃ j i, i ∈ K j) :
    Cone.unstable (flatMap L η K) (coords m S) := by
  let C := (coords m).toContinuousLinearMap
  let D := (coords m).symm.toContinuousLinearMap
  have hd : HasStrictFDerivAt (pureMap L η K) (jac η K) (D (coords m S)) := by
    simp only [D,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
    exact jac_spec hn
  have h' : HasStrictFDerivAt (flatMap L η K) (C.comp ((jac η K).comp D)) (coords m S) :=
    C.hasStrictFDerivAt.comp _ (hd.comp _ D.hasStrictFDerivAt)
  refine ⟨_,h',?_,coords m (witness m),?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := (coords m).surjective x
    obtain ⟨v,rfl⟩ := (coords m).surjective y
    simpa [C,D] using (jac_symm (η := η) (K := K) u v)
  · simpa [C,D] using jac_large hη h

#print axioms unstable_limit
#print axioms jac_spec
#print axioms jac_symm
#print axioms jac_large
end MAIS.CoinLine
