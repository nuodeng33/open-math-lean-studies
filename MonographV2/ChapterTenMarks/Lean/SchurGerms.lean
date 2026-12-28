import PairGerms
import ChamberPhysical
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Matrix
open Perturbed.Chamber Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
def ordinaryDir (j : Fin 5) : Target := fun i => if i.val=dir j then 1 else 0
def errorRow (u : Raw45→ℝ) := fderiv ℝ (movingNormal u) baseR
def d2 (u v:Raw45→ℝ) := errorRow u (commonV 0)*errorRow v (commonV 1)-errorRow u (commonV 1)*errorRow v (commonV 0)
def corrA (u v:Raw45→ℝ) (j:Fin 5) := errorRow u (commonV 1)*errorRow v (commonV j)-errorRow u (commonV j)*errorRow v (commonV 1)
def corrB (u v:Raw45→ℝ) (j:Fin 5) := errorRow u (commonV j)*errorRow v (commonV 0)-errorRow u (commonV 0)*errorRow v (commonV j)
def adjusted (u v:Raw45→ℝ) (j:Fin 5) : Raw45 := d2 u v • commonV j + corrA u v j • commonV 0 + corrB u v j • commonV 1
theorem cancellation (u v:Raw45→ℝ) (j:Fin 5) : errorRow u (adjusted u v j)=0 ∧ errorRow v (adjusted u v j)=0 := by
  simp only [adjusted,map_add,map_smul,smul_eq_mul,d2,corrA,corrB]
  constructor <;> ring
theorem detfrom (u:Fin 7→Raw45→ℝ) (s:Fin 35) (q:Fin 3) :
    errorRow (u (label s 2)) (adjusted (u (label s 0)) (u (label s 1)) (cols q 2)) =
      projectedNormal u s q := by
  simp [errorRow,adjusted,map_add,map_smul,smul_eq_mul,d2,corrA,corrB,projectedNormal,det3,cols]
  ring
theorem ordinary_analytic : AnalyticAt ℝ targetOf baseR := analyticAt_pi_iff.mpr (fun i => output_analytic i.val)
theorem ordinary_maps (j:Fin 5) : fderiv ℝ targetOf baseR (commonV j) = ordinaryDir j := by
  have hp:= (((hasDerivAt_id' (0:ℝ)).smul_const (commonV j)).const_add baseR)
  have path : HasDerivAt (fun s : ℝ => baseR+s • commonV j) (commonV j) 0 := by simpa using hp
  have hd : HasFDerivAt targetOf (fderiv ℝ targetOf baseR) (baseR+(0:ℝ) • commonV j) := by
    simpa only [zero_smul,add_zero] using ordinary_analytic.differentiableAt.hasFDerivAt
  have h2 := HasFDerivAt.comp_hasDerivAt (f:=fun s : ℝ => baseR+s • commonV j) (l:=targetOf) (0:ℝ) hd path
  funext k
  have hp := (ContinuousLinearMap.proj (R:=ℝ) k).hasFDerivAt.comp_hasDerivAt 0 h2
  have h3 := (eYout k.val).hasDerivAt_real baseR (commonV j)
  rw [output_five_directions k j] at h3
  change HasDerivAt (fun s:ℝ => ((rawData (baseR+s • commonV j)).Y.coeff k.val)) _ 0 at hp
  simp_rw [output_eq] at hp
  exact hp.unique h3
theorem ord_zero : ordinaryDir 0 = 0 ∧ ordinaryDir 1=0 := by
  constructor <;> funext k <;> have h:=k.isLt
  · change (if k.val=43 then 1 else 0:ℝ)=0
    split <;> simp_all
  · change (if k.val=44 then 1 else 0:ℝ)=0
    split <;> simp_all
theorem ordinary_adjust (u v:Raw45→ℝ) (j:Fin 5) :
    fderiv ℝ targetOf baseR (adjusted u v j)=d2 u v • ordinaryDir j := by
  simp [adjusted,map_add,map_smul,ordinary_maps,ord_zero]
end
end Chapter10.WeakJacobian.Paper.Pert
