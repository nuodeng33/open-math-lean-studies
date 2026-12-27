import MixedSecant
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots
noncomputable section
open Set Filter Topology
def cubeR (f : ℝ→ℝ) : ℝ→ℝ := dslope (quadR f) 0
theorem cube_exact (f : ℝ→ℝ) (v:ℝ) :
 f v=f 0+v*deriv f 0+v^2*quadR f 0+v^3*cubeR f v := by
 have b:=sub_smul_dslope (quadR f) 0 v
 simp only [sub_zero,smul_eq_mul] at b
 unfold cubeR
 linear_combination (quadR_exact f v) - v^2*b

def pairSection (V : Fin 9→ℝ) (L:ℝ→Fin 5→ℝ) (x y : ℝ) (i:Fin 9) :=
 V i+∑ j,(hCon i j*(L x j-x*secantSlope x y (L x j) (L y j))+
  gCon i j*secantSlope x y (L x j) (L y j))
def baseSection (V : Fin 9→ℝ) (L:ℝ→Fin 5→ℝ) (i:Fin 9) :=
 V i+∑ j,(hCon i j*L 0 j + gCon i j*deriv (fun t=>L t j) 0)
def sigmaCoeff (L:ℝ→Fin 5→ℝ) (s:ℝ) (i:Fin 9) :=
 ∑ j,gCon i j * quadR (fun t=>L t j) s
def productCoeff (L:ℝ→Fin 5→ℝ) (r:ℝ) (i:Fin 9) :=
 -∑ j,
   (hCon i j * (quadR (fun t=>L t j) 0 + r/2*(cubeR (fun t=>L t j) r-cubeR (fun t=>L t j) (-r))) +
    gCon i j * ((cubeR (fun t=>L t j) r+cubeR (fun t=>L t j) (-r))/2))

private theorem sigma_one (f:ℝ→ℝ) (h g :ℝ) {r:ℝ} (hr:r≠0) :
 h*(f r-r*secantSlope r 0 (f r) (f 0))+g*secantSlope r 0 (f r) (f 0) =
 (h*f 0+g*deriv f 0)+r*(g*quadR f r) := by
 have hs : secantSlope r 0 (f r) (f 0)=deriv f 0+r*quadR f r := by
  unfold secantSlope;rw [sub_zero];apply (div_eq_iff hr).mpr
  linear_combination quadR_exact f r
 rw [hs];linear_combination h*(quadR_exact f r)

private theorem opposite_one (f:ℝ→ℝ) (h g :ℝ) {r:ℝ} (hr:r≠0) :
 h*(f r-r*secantSlope r (-r) (f r) (f (-r)))+g*secantSlope r (-r) (f r) (f (-r)) =
 (h*f 0+g*deriv f 0)+r^2*(h*(quadR f 0+r/2*(cubeR f r-cubeR f (-r)))+
   g*((cubeR f r+cubeR f (-r))/2)) := by
 have he : r-(-r)≠0 := by intro k;apply hr;linarith
 have hs : secantSlope r (-r) (f r) (f (-r))=deriv f 0+r^2*(cubeR f r+cubeR f (-r))/2 := by
  unfold secantSlope;apply (div_eq_iff he).mpr
  linear_combination (cube_exact f r) - (cube_exact f (-r))
 rw [hs];linear_combination h*(cube_exact f r)

/-- Two genuine physical axes in symmetric position coordinates: (σ,π)=(r,0)
and (0,-r²). No analytic continuation to the negative discriminant is assumed. -/
theorem symmetric_axes (V : Fin 9→ℝ) (L : ℝ→Fin 5→ℝ)
 (ha:∀j,AnalyticAt ℝ (fun t=>L t j) 0) (i : Fin 9) :
 AnalyticAt ℝ (fun r=>sigmaCoeff L r i) 0 ∧
 AnalyticAt ℝ (fun r=>productCoeff L r i) 0 ∧
 (∀ r:ℝ, r≠0 →
 pairSection V L r 0 i=baseSection V L i+r*sigmaCoeff L r i ∧
 pairSection V L r (-r) i=baseSection V L i+(-r^2)*productCoeff L r i) ∧
 productCoeff L 0 i =
 -∑ j,(hCon i j*quadR (fun t=>L t j) 0 + gCon i j*cubeR (fun t=>L t j) 0) := by
 have aq j : AnalyticAt ℝ (quadR (fun t=>L t j)) 0 := ((ha j).dslope 0).dslope 0
 have ac j : AnalyticAt ℝ (cubeR (fun t=>L t j)) 0 := (aq j).dslope 0
 refine ⟨?_,?_,?_,?_⟩
 · unfold sigmaCoeff;apply Finset.analyticAt_fun_sum;intro j _;exact analyticAt_const.mul (aq j)
 · unfold productCoeff;apply AnalyticAt.neg;apply Finset.analyticAt_fun_sum
   intro j _
   have aa := ac j
   have ab : AnalyticAt ℝ (fun r=>cubeR (fun t=>L t j) (-r)) 0 := by
     have e : AnalyticAt ℝ (cubeR (fun t=>L t j)) (-(0:ℝ)) := by simpa only [neg_zero] using aa
     exact e.comp (show AnalyticAt ℝ (fun r:ℝ=> -r) 0 from analyticAt_id.neg)
   fun_prop (disch := norm_num)
 · intro r hr;constructor
   · unfold pairSection baseSection sigmaCoeff
     have e (j:Fin 5) := sigma_one (fun t=>L t j) (hCon i j) (gCon i j) hr
     simp_rw [e];rw [Finset.sum_add_distrib,Finset.mul_sum];ring
   · unfold pairSection baseSection productCoeff
     have e (j:Fin 5) := opposite_one (fun t=>L t j) (hCon i j) (gCon i j) hr
     simp_rw [e];rw [Finset.sum_add_distrib,neg_mul_neg,Finset.mul_sum];ring
 · unfold productCoeff;congr 1;apply Finset.sum_congr rfl;intro j _;simp

theorem physical_symmetric_axes :
 ∃ y∈Ioo lo hi, Phi y=0 ∧ ∃ Y Z : ℝ→ℝ, AnalyticAt ℝ Y 0 ∧ AnalyticAt ℝ Z 0 ∧
 Y 0=y ∧ Z 0=zeroArm y ∧ (∀ᶠ v in 𝓝 (0:ℝ), reciprocalRows v (Y v) (Z v)=(0,0)) ∧
 let L:=fun v=>upperFive (solalpha y) (sollambda y) (solell y) v (Y v) (Z v)
 ∀ (V:Fin 9→ℝ) (i:Fin 9),∀r:ℝ,r≠0 →
 pairSection V L r 0 i=baseSection V L i+r*sigmaCoeff L r i ∧
 pairSection V L r (-r) i=baseSection V L i+(-r^2)*productCoeff L r i := by
 obtain ⟨y,hy,hp,_,_,_,_,_,Y,Z,ay,az,ey,ez,rows,_⟩ := five_interpolants_on_true_germ
 refine ⟨y,hy,hp,Y,Z,ay,az,ey,ez,rows,?_⟩
 exact fun V i=>(symmetric_axes V _ (fun j=>upperFive_analytic ay az _ _ _ j) i).2.2.1
#print axioms symmetric_axes
#print axioms physical_symmetric_axes
end
end StructureCompetition.Physical45.CompensationRoots
