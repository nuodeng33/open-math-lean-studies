import MixedSecant
import FiniteRealGerms
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots
noncomputable section
open Set Filter Topology

/-- Single coefficient of the secant, differentiated at its first finite node. -/
theorem secant_slot {f:ℝ→ℝ} {v w k:ℝ} (hw:v≠w) (hf:HasDerivAt f k v) (H G m:ℝ) :
 HasDerivAt (fun t=>H*(f t-t*secantSlope t w (f t) m)+G*secantSlope t w (f t) m)
 ((G-w*H)*(k-secantSlope v w (f v) m)/(v-w)) v := by
 let hn:=sub_ne_zero.mpr hw
 have dq:HasDerivAt (fun t=>secantSlope t w (f t) m)
   ((k*(v-w)-(f v-m)*1)/(v-w)^2) v := (hf.sub_const m).div ((hasDerivAt_id' v).sub_const w) hn
 have D:=((hf.sub ((hasDerivAt_id' v).mul dq)).const_mul H).add (dq.const_mul G)
 convert D using 1
 unfold secantSlope
 field_simp [hn]
 ring
theorem pair_slot_symmetric (H G v w l m:ℝ) (h:v≠w):
 H*(l-v*secantSlope v w l m)+G*secantSlope v w l m=
 H*(m-w*secantSlope w v m l)+G*secantSlope w v m l:=by
 unfold secantSlope;field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr h.symm];ring

theorem secant_first_column {f:ℝ→Fin 5→ℝ} {v w:ℝ} (hw:v≠w) (hf:∀j,DifferentiableAt ℝ (fun t=>f t j) v)
 (V:Fin 9→ℝ) (m:Fin 5→ℝ) (i:Fin 9):
 HasDerivAt (fun t=>mixedTarget V w m f t i)
 (∑j,(gCon i j - w*hCon i j)*(deriv (fun t=>f t j) v - secantSlope v w (f v j) (m j))/(v-w)) v := by
 apply HasDerivAt.const_add
 exact HasDerivAt.fun_sum (fun j _=>secant_slot hw (hf j).hasDerivAt _ _ _)

/-- All five upper mark coefficients of each of the three distinct true
finite lower branches are analytic, using the original discriminant guard. -/
theorem actual_finite_upper_germ {y v:ℝ} (hy:y∈Ioo lo hi) (hp:Phi y=0)
 (hv:v≠0) (he:finiteTest y v⁻¹=0) (α l e:ℝ):
 ∃ Y Z:ℝ→ℝ, Y v=y-tangentSlope y*v ∧
 Z v=upperArm v (y-tangentSlope y*v) ∧ AnalyticAt ℝ Y v ∧ AnalyticAt ℝ Z v ∧
 (∀ᶠ t in 𝓝 v,reciprocalRows t (Y t) (Z t)=(0,0)) ∧
 ∀j,AnalyticAt ℝ (fun t=>upperFive α l e t (Y t) (Z t) j) v := by
 obtain ⟨Y,Z,ey,ez,ay,az,actual,_⟩:=true_finite_lower_germ hy hp hv he
 refine ⟨Y,Z,ey,ez,ay,az,actual,?_⟩
 have hh:=upper_whole_guard hy (Or.inr he)
 have hD:1-4*v*(-1-Y v)≠0:=by
  rw [ey]; intro h;apply hh; simp [upperWhole,h]
 intro j
 refine Fin.cases ?_ (fun j=>?_) j
 · change AnalyticAt ℝ (fun t=>upperConstant α l e t (Y t) (Z t)) v
   dsimp only [upperConstant];fun_prop (disch := assumption)
 · change AnalyticAt ℝ (fun t=>upperPositive α l e t (-1-Y t) (Z t) j) v
   have ee: (fun t=>upperPositive α l e t (-1-Y t) (Z t) j)=_:=funext (fun t=>upper_affine α l e t (-1-Y t) (Z t) j)
   rw [ee];fun_prop

/-- For every pair of distinct genuine finite positions, both true position
columns of its nine original secant-energy coefficients. The second column
is written in the symmetric ordering, with pair_slot_symmetric identifying
the two output formulas away from the diagonal. -/
theorem physical_finite_pair_columns {y v w:ℝ} (hy:y∈Ioo lo hi) (hp:Phi y=0)
 (hv:v≠0) (hw:w≠0) (hvf:finiteTest y v⁻¹=0) (hwf:finiteTest y w⁻¹=0)
 (hvw:v≠w) (α l e:ℝ):
 ∃ Y Z U T:ℝ→ℝ, (∀ᶠ t in 𝓝 v,reciprocalRows t (Y t) (Z t)=(0,0)) ∧
 (∀ᶠ t in 𝓝 w,reciprocalRows t (U t) (T t)=(0,0)) ∧
 (Y v=y-tangentSlope y*v ∧ U w=y-tangentSlope y*w) ∧
 let f:=fun t=>upperFive α l e t (Y t) (Z t)
 let g:=fun t=>upperFive α l e t (U t) (T t)
 ∀V i,
 HasDerivAt (fun t=>mixedTarget V w (g w) f t i)
 (∑j,(gCon i j-w*hCon i j)*(deriv (fun t=>f t j) v-secantSlope v w (f v j) (g w j))/(v-w)) v ∧
 HasDerivAt (fun t=>mixedTarget V v (f v) g t i)
 (∑j,(gCon i j-v*hCon i j)*(deriv (fun t=>g t j) w-secantSlope w v (g w j) (f v j))/(w-v)) w := by
 obtain ⟨Y,Z,ey,_,_,_,aa,fa⟩:=actual_finite_upper_germ hy hp hv hvf α l e
 obtain ⟨U,T,eu,_,_,_,bb,ga⟩:=actual_finite_upper_germ hy hp hw hwf α l e
 exact ⟨Y,Z,U,T,aa,bb,⟨ey,eu⟩,fun V i=>⟨secant_first_column hvw (fun j=>(fa j).differentiableAt) V _ i,secant_first_column hvw.symm (fun j=>(ga j).differentiableAt) V _ i⟩⟩
#print axioms physical_finite_pair_columns
end
end StructureCompetition.Physical45.CompensationRoots
