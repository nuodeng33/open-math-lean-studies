import CubicThreeColumns
import QuadraticNormals
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots
open Filter Topology
noncomputable section
def curveMark (p:Theta3) (Y Z:ℝ→ℝ) (t:ℝ) (i:Fin 5):ℝ:=mark3 p t (Y t) (Z t) i
theorem curveMark_direction_deriv (p d:Theta3) (s:ℝ) {Y Z:ℝ→ℝ} (a:AnalyticAt ℝ Y 0)
 (b:AnalyticAt ℝ Z 0) (j:Fin 5):
 deriv (fun t=>curveMark (step3 p d s) Y Z t j) 0=
 deriv (fun t=>curveMark p Y Z t j) 0+s*(deriv (fun t=>curveMark d Y Z t j) 0-deriv (fun t=>curveMark 0 Y Z t j) 0):=by
 have e:(fun t=>curveMark (step3 p d s) Y Z t j)=fun t=>curveMark p Y Z t j+s*(curveMark d Y Z t j-curveMark 0 Y Z t j):=by
  funext t;exact mark3_affine p d s t (Y t) (Z t) j
 have h (q:Theta3):DifferentiableAt ℝ (fun t=>curveMark q Y Z t j) 0:=(upperFive_analytic a b _ _ _ j).differentiableAt
 rw [e];exact (((h p).hasDerivAt).add (((h d).hasDerivAt.sub (h 0).hasDerivAt).const_mul s)).deriv
def diag3 (p:Theta3) (Y Z:ℝ→ℝ) (i:Fin 9):ℝ:=baseSection (bg3 p) (curveMark p Y Z) i
theorem diag3_columns (p d:Theta3) {Y Z:ℝ→ℝ} (a:AnalyticAt ℝ Y 0) (b:AnalyticAt ℝ Z 0) (i:Fin 9):
 HasDerivAt (fun s=>diag3 (step3 p d s) Y Z i)
 (diag3 d Y Z i-diag3 0 Y Z i) 0:=by
 let R:=diag3 p Y Z i
 let D:=diag3 d Y Z i-diag3 0 Y Z i
 have e:(fun s=>diag3 (step3 p d s) Y Z i)=fun s=>R+s*D:=by
  funext s
  dsimp only [R,D,diag3,baseSection]
  rw [bg3_affine]
  have hrow (j:Fin 5):
   hCon i j * curveMark (step3 p d s) Y Z 0 j+gCon i j*deriv (fun t=>curveMark (step3 p d s) Y Z t j) 0=
   (hCon i j*curveMark p Y Z 0 j+gCon i j*deriv (fun t=>curveMark p Y Z t j) 0)+
   s*((hCon i j*curveMark d Y Z 0 j+gCon i j*deriv (fun t=>curveMark d Y Z t j) 0)-
      (hCon i j*curveMark 0 Y Z 0 j+gCon i j*deriv (fun t=>curveMark 0 Y Z t j) 0)):=by
      rw [curveMark_direction_deriv p d s a b]
      rw [show curveMark (step3 p d s) Y Z 0 j=curveMark p Y Z 0 j+s*(curveMark d Y Z 0 j-curveMark 0 Y Z 0 j) from mark3_affine p d s _ _ _ j]
      ring
  simp_rw [hrow]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib]
  ring
 rw [e];exact (by simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const D).const_add R)
theorem original_diag_three {y:ℝ} (hy:Phi y=0): ∃Y Z:ℝ→ℝ,
 Y 0=y ∧ Z 0=zeroArm y ∧ (∀ᶠ t in 𝓝 (0:ℝ),reciprocalRows t (Y t) (Z t)=(0,0)) ∧
 ∀p d i,HasDerivAt (fun s=>diag3 (step3 p d s) Y Z i) (diag3 d Y Z i-diag3 0 Y Z i) 0:=by
 obtain ⟨Y,Z,ey,ez,a,b,_,rows,_⟩:=true_lower_germ hy
 exact ⟨Y,Z,ey,ez,rows,fun p d i=>diag3_columns p d a b i⟩
#print axioms original_diag_three
end
end StructureCompetition.Physical45.CompensationRoots
