module

public import AllPertColumns
public import PertResponse
public import PertStack

@[expose] public section
namespace Chapter10.WeakJacobian.Paper.Pert
open Perturbed.Tab Matrix
open StructureCompetition.SevenMarks
noncomputable section
def fixedMap (t u : ℝ) (z : Raw45) : Raw45 := fun k =>
  if k.val<43 then ((rawData z).Y).coeff k.val
  else if k.val=43 then response t z else response u z
theorem output_eq (k : ℕ) (z : Raw45) :
    ((rawData z).Y).coeff k=(eYout k).eval z := by
  rw [actual_raw_Y,denotes_Yout]
theorem fixed_diff (t u : ℝ) (z : Raw45) : DifferentiableAt ℝ (fixedMap t u) z := by
  apply differentiableAt_pi.mpr
  intro k
  by_cases hk : k.val<43
  · simp only [fixedMap,hk,ite_true,output_eq]
    exact (eYout k.val).diffAt z
  by_cases hk' : k.val=43
  · simpa only [fixedMap,hk,hk',ite_false,ite_true,Nat.lt_irrefl] using response_diff z t
  · simpa only [fixedMap,hk,hk',ite_false] using response_diff z u
theorem output_real_entry (k : Fin 43) (b : Fin 45) :
    (eYout k.val).jet baseR (basisVec b) =
      Perturbed.Tab.P ⟨k.val,by omega⟩ b := by
  have hb : basisVec b=fun j : Fin 45 => (unitQ b j : ℝ) := by
    funext j; by_cases h : j=b <;> simp [basisVec,unitQ,h]
  rw [hb]
  change (eYout k.val).jet (fun j => (baseQ j : ℝ)) _ = _
  rw [Expr.jet_ratCast,all_output_rows k b]
  rfl
theorem basis_direction (t u : ℝ) (k b : Fin 45) :
    HasDerivAt (fun s : ℝ => fixedMap t u (fun i => baseR i + s*basisVec b i) k)
      (stackPair t u k b) 0 := by
  by_cases hk : k.val<43
  · simp only [fixedMap,stackPair,hk,ite_true,output_eq]
    simpa only [output_real_entry ⟨k.val,hk⟩ b] using (eYout k.val).hasDerivAt_real baseR (basisVec b)
  have hr (v : ℝ) : HasDerivAt
      (fun s : ℝ => response v (fun i => baseR i + s * basisVec b i)) (mix v N b) 0 := by
    have h:=normal_direction v (basisVec b)
    simp_rw [jets_entry] at h
    convert h using 1
    simp [mix,N,Nq,normalLin,comb, Pi.add_apply, Pi.smul_apply,smul_eq_mul,sub_eq_add_neg]
    ring
  by_cases hk' : k.val=43
  · simpa only [fixedMap,stackPair,hk,hk',ite_false,ite_true,Nat.lt_irrefl] using hr t
  · simpa only [fixedMap,stackPair,hk,hk',ite_false] using hr u
theorem fderiv_entry (t u : ℝ) (k b : Fin 45) :
    fderiv ℝ (fixedMap t u) baseR (basisVec b) k = stackPair t u k b := by
  have hp : HasDerivAt (fun s : ℝ => baseR + s • basisVec b) (basisVec b) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (basisVec b)).const_add baseR)
  have hd : HasFDerivAt (fixedMap t u) (fderiv ℝ (fixedMap t u) baseR) (baseR + (0:ℝ) • basisVec b) := by
    simpa only [zero_smul,add_zero] using (fixed_diff t u baseR).hasFDerivAt
  have he := (ContinuousLinearMap.proj (R:=ℝ) k).hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 hp)
  exact he.unique (basis_direction t u k b)
set_option maxHeartbeats 1500000 in
theorem fderiv_rank {t u : ℝ} (rt : Example.R true t=0) (ru : Example.R true u=0) (htu : t≠u) :
    Function.Injective (fderiv ℝ (fixedMap t u) baseR) := by
  have eq (w : Raw45) : fderiv ℝ (fixedMap t u) baseR w = stackPair t u *ᵥ w := by
    have expan : w=∑ b : Fin 45, w b • basisVec b := by
      funext k
      simp [Finset.sum_apply, basisVec]
    conv_lhs => rw [expan,map_sum]
    funext k
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,fderiv_entry]
    change (∑ b : Fin 45, w b * stackPair t u k b) = ∑ b : Fin 45, stackPair t u k b * w b
    exact Finset.sum_congr rfl (fun b _ => mul_comm (w b) _)
  intro x y h
  exact Matrix.mulVec_injective_of_det_ne_zero (detStack rt ru htu) ((eq x).symm.trans (h.trans (eq y)))
#print axioms fderiv_rank
end
end Chapter10.WeakJacobian.Paper.Pert
