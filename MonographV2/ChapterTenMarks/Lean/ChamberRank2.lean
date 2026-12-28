import ChamberLabels
import ChamberAll
namespace Perturbed.Chamber
theorem sub4_map {A B : Type*} (g:A→B) (v:Fin 4→A) (p:Fin 4) (i:Fin 3) :
    sub4 (fun k => g (v k)) p i = g (sub4 v p i) := by
  fin_cases p <;> fin_cases i <;> rfl
theorem sub4_label (v:Fin 4→Fin 5→ℝ) (p:Fin 4) (i:Fin 3) :
    sub4 (fourNormal v) p i = fourNormal v (sub4 id p i) := sub4_map _ id _ _
noncomputable section
def anyProj (W:Fin 7 → Fin 5 →ℝ) (t:Fin 35) : Fin 3 →ℝ :=
  minor3 (W (label t 0)) (W (label t 1)) (W (label t 2))
theorem forced_det (W:Fin 7→Fin 5→ℝ) (a b c:Fin 35) (hab:a<b) (hbc:b<c) (he:eligible a b c=false) :
    det3 (anyProj W a) (anyProj W b) (anyProj W c)=0 := by
  let z:=witness a b c
  let v (i:Fin 4) := W (qlabel z.1 i)
  have h := classified a b c hab hbc he
  have hx (i:Fin 3) : anyProj W (![a,b,c] i) = sub4 (fourNormal v) z.2 i := by
    rw [sub4_label]
    unfold anyProj fourNormal v
    simp_rw [sub4_map]
    rw [h i 0,h i 1,h i 2]
  have H:=four_relation v z.2
  rw [← hx 0,← hx 1,← hx 2] at H
  exact H
theorem rank_defect {W:Fin 7 →Fin 5→ℝ} {a b c:Fin 35} (hab:a<b) (hbc:b<c) (he:eligible a b c=false) :
    ¬LinearIndependent ℝ ![anyProj W a,anyProj W b,anyProj W c] := by
  intro h
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![anyProj W a,anyProj W b,anyProj W c]
  have hd : M.det = 0 := by
    rw [Matrix.det_fin_three]
    have hh := forced_det W a b c hab hbc he
    simp [M]
    unfold det3 at hh
    linear_combination hh
  have hu := (Matrix.linearIndependent_row_iff_isUnit (A:=M)).mp h
  exact ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero hd
end
end Perturbed.Chamber
namespace Chapter10.WeakJacobian.Paper.Pert
open Perturbed.Chamber Perturbed.Five
noncomputable section
theorem physical_defect (u:Fin 7→Raw45→ℝ) {a b c:Fin 35} (hab:a<b) (hbc:b<c) (he:eligible a b c=false) :
    ¬LinearIndependent ℝ ![projectedNormal u a,projectedNormal u b,projectedNormal u c] := by
  exact rank_defect (W:=fun r j => fderiv ℝ (movingNormal (u r)) baseR (commonV j)) hab hbc he
#print axioms physical_defect
end
end Chapter10.WeakJacobian.Paper.Pert
