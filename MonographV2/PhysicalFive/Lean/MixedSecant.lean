import UpperFive
import Mathlib.Analysis.Calculus.DSlope
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots
noncomputable section
open Set Filter Topology
def quadR (f : ℝ → ℝ) : ℝ → ℝ := dslope (dslope f 0) 0
theorem quadR_exact (f : ℝ → ℝ) (v : ℝ) :
 f v=f 0+v*deriv f 0+v^2*quadR f v := by
 have a := sub_smul_dslope f 0 v
 have b := sub_smul_dslope (dslope f 0) 0 v
 simp only [sub_zero,smul_eq_mul,dslope_same] at a b
 dsimp [quadR]
 linear_combination -a - v*b
theorem upperFive_analytic {Y Z : ℝ→ℝ} (ay : AnalyticAt ℝ Y 0)
 (az : AnalyticAt ℝ Z 0) (α l e : ℝ) (i : Fin 5) :
 AnalyticAt ℝ (fun v => upperFive α l e v (Y v) (Z v) i) 0 := by
 refine Fin.cases ?_ (fun j => ?_) i
 · change AnalyticAt ℝ (fun v => upperConstant α l e v (Y v) (Z v)) 0
   dsimp only [upperConstant]
   fun_prop (disch := norm_num)
 · change AnalyticAt ℝ (fun v => upperPositive α l e v (-1-Y v) (Z v) j) 0
   have eqn : (fun v => upperPositive α l e v (-1-Y v) (Z v) j) = _ := funext (fun v => upper_affine α l e v (-1-Y v) (Z v) j)
   rw [eqn]
   fun_prop
-- Coefficients in increasing degree of the original central F+G and G.
def gWt (n : ℕ) : ℝ := match n with
 | 0 => -1 | 1 => -1 | 3 => 1 | 4 => -1 | 5 => 1 | _ => 0
def hWt (n : ℕ) : ℝ := match n with
 | 0 => 3 | 1 => 2 | 4 => -1 | 5 => 2 | 6 => 1 | _ => 0
def hCon (i : Fin 9) (j : Fin 5) : ℝ := if j.val ≤ i.val then hWt (i.val-j.val) else 0
def gCon (i : Fin 9) (j : Fin 5) : ℝ := if j.val ≤ i.val then gWt (i.val-j.val) else 0
def secantSlope (v w l m : ℝ) := (l-m)/(v-w)
def mixedTarget (V : Fin 9→ℝ) (w : ℝ) (m : Fin 5→ℝ)
 (L : ℝ→Fin 5→ℝ) (v : ℝ) (i : Fin 9) :=
 V i + ∑ j, (hCon i j*(L v j-v*secantSlope v w (L v j) (m j)) +
    gCon i j*secantSlope v w (L v j) (m j))
def targetCenter (V : Fin 9→ℝ) (y : ℝ) (i : Fin 9) :=
 V i+∑ j,(hCon i j*intercept y j+gCon i j*gradient y j)
def quadraticColumn (L : ℝ→Fin 5→ℝ) (w v : ℝ) (i : Fin 9) :=
 ∑ j, ((gCon i j-w*hCon i j)/(v-w))*quadR (fun t=>L t j) v

private theorem secant_exact {a b w v f m H G r : ℝ} (hw : v≠w)
 (hf : f=a+v*b+v^2*r) (hm : m=a+w*b) :
 H*(f-v*secantSlope v w f m)+G*secantSlope v w f m=
 (H*a+G*b)+v^2*((G-w*H)/(v-w)*r) := by
 rw [hf,hm]; unfold secantSlope; field_simp [sub_ne_zero.mpr hw]; ring

theorem mixed_exact {L : ℝ→Fin 5→ℝ} {m : Fin 5→ℝ} {y w v : ℝ}
 (h : ∀ j,L 0 j=intercept y j ∧ HasDerivAt (fun t=>L t j) (gradient y j) 0)
 (hm : ∀ j,m j=intercept y j+w*gradient y j) (hw : v≠w)
 (V : Fin 9→ℝ) (i : Fin 9) :
 mixedTarget V w m L v i=targetCenter V y i+v^2*quadraticColumn L w v i := by
 unfold mixedTarget targetCenter quadraticColumn
 have H (j : Fin 5) := secant_exact (H:=hCon i j) (G:=gCon i j) hw
      (by simpa only [(h j).1,(h j).2.deriv] using quadR_exact (fun t=>L t j) v) (hm j)
 simp_rw [H]; rw [Finset.sum_add_distrib, Finset.mul_sum]; ring

theorem mixed_quadratic_true {L : ℝ→Fin 5→ℝ} {m : Fin 5→ℝ} {y w : ℝ}
 (ha : ∀ j,AnalyticAt ℝ (fun v=>L v j) 0)
 (h : ∀ j,L 0 j=intercept y j ∧ HasDerivAt (fun t=>L t j) (gradient y j) 0)
 (hm : ∀ j,m j=intercept y j+w*gradient y j) (hw : w≠0)
 (V : Fin 9→ℝ) (i : Fin 9) :
 AnalyticAt ℝ (fun v=>quadraticColumn L w v i) 0 ∧
 (∀ᶠ v in 𝓝 (0:ℝ), mixedTarget V w m L v i=targetCenter V y i+v^2*quadraticColumn L w v i) ∧
 HasDerivAt (fun v=>mixedTarget V w m L v i) 0 0 ∧
 quadraticColumn L w 0 i=∑ j,(hCon i j-gCon i j/w)*quadR (fun v=>L v j) 0 := by
 have hn : (0:ℝ)-w≠0 := sub_ne_zero.mpr (Ne.symm hw)
 have a : AnalyticAt ℝ (fun v=>quadraticColumn L w v i) 0 := by
   unfold quadraticColumn quadR
   apply Finset.analyticAt_fun_sum
   intro j _
   exact (analyticAt_const.div (analyticAt_id.sub analyticAt_const) hn).mul (((ha j).dslope 0).dslope 0)
 have ev : ∀ᶠ v in 𝓝 (0:ℝ), mixedTarget V w m L v i=targetCenter V y i+v^2*quadraticColumn L w v i :=
   by
     have nn : ∀ᶠ v in 𝓝 (0:ℝ), v≠w := isOpen_ne.mem_nhds (Ne.symm hw)
     exact nn.mono (fun v hv=>mixed_exact h hm hv V i)
 refine ⟨a,ev,?_,?_⟩
 · have d := ((hasDerivAt_id' (0:ℝ)).pow 2).mul a.differentiableAt.hasDerivAt
   have dc := d.const_add (targetCenter V y i)
   apply HasDerivAt.congr_of_eventuallyEq _ ev
   simpa using dc
 · unfold quadraticColumn
   apply Finset.sum_congr rfl; intro j _
   congr 1; field_simp; ring
/-- On the actual central compensation solution, formula (5) holds for every
admissible finite mark against the genuine implicit lower germ at infinity.
The additive background V is arbitrary, hence unchanged also at the true Vθ. -/
theorem physical_mixed_three :
 ∃ y ∈ Ioo lo hi, Phi y=0 ∧ 0<solalpha y ∧ sollambda y<0 ∧ 0<solell y ∧
 0<1+(77/9)*sollambda y ∧ ∃ Y Z : ℝ→ℝ, AnalyticAt ℝ Y 0 ∧ AnalyticAt ℝ Z 0 ∧
 Y 0=y ∧ Z 0=zeroArm y ∧
 (∀ᶠ v in 𝓝 (0:ℝ),reciprocalRows v (Y v) (Z v)=(0,0)) ∧
 let L := fun v=>upperFive (solalpha y) (sollambda y) (solell y) v (Y v) (Z v)
 ∀ w z, w≠0 → finiteTest y w⁻¹=0 →
 reciprocalRows w (y-tangentSlope y*w) z=(0,0) →
 let m := upperFive (solalpha y) (sollambda y) (solell y) w (y-tangentSlope y*w) z
 ∀ (V : Fin 9→ℝ) (i : Fin 9),
 AnalyticAt ℝ (fun v=>quadraticColumn L w v i) 0 ∧
 (∀ᶠ v in 𝓝 (0:ℝ), mixedTarget V w m L v i=targetCenter V y i+v^2*quadraticColumn L w v i) ∧
 HasDerivAt (fun v=>mixedTarget V w m L v i) 0 0 ∧
 quadraticColumn L w 0 i=∑ j,((hCon i j-gCon i j/w)*quadR (fun v=>L v j) 0) := by
 obtain ⟨y,hy,hp,a,b,c,d,values,Y,Z,ay,az,eY,eZ,rows,contact⟩:=five_interpolants_on_true_germ
 refine ⟨y,hy,hp,a,b,c,d,Y,Z,ay,az,eY,eZ,rows,?_⟩
 dsimp only
 intro w z hw hf hr V i
 exact mixed_quadratic_true (fun j=>upperFive_analytic ay az _ _ _ j) contact
   (values w z (Or.inr hf) hr) hw V i
#print axioms physical_mixed_three

#print axioms mixed_quadratic_true
end
end StructureCompetition.Physical45.CompensationRoots
