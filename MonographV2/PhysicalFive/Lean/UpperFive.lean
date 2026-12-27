import UpperInterpolation
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots
noncomputable section
open Set Filter Topology

/-- The five upper-mark polynomial coefficients, in degree-zero,
then degrees 1,2,3,4 order. The arm at arbitrary Y is x=-1-Y. -/
def upperFive (α l e v Y z : ℝ) : Fin 5 → ℝ :=
 Fin.cases (upperConstant α l e v Y z) (upperPositive α l e v (-1-Y) z)
def intercept (y : ℝ) : Fin 5 → ℝ := Fin.cases (solH0 y)
 (upperPositive (solalpha y) (sollambda y) (solell y) 0 (-1-y) 0)
def gradient (y : ℝ) : Fin 5 → ℝ := Fin.cases (solH1 y) (fun j =>
 upperPositive (solalpha y) (sollambda y) (solell y) 1 ((-1-y)+tangentSlope y) 0 j-
 upperPositive (solalpha y) (sollambda y) (solell y) 0 (-1-y) 0 j)

theorem upperFive_values {y v z : ℝ} (hy : y∈Ioo lo hi) (hp : Phi y=0)
 (he : v=0 ∨ finiteTest y v⁻¹=0)
 (hz : reciprocalRows v (y-tangentSlope y*v) z=(0,0)) (i : Fin 5) :
 upperFive (solalpha y) (sollambda y) (solell y) v (y-tangentSlope y*v) z i =
   intercept y i+v*gradient y i := by
 refine Fin.cases ?_ (fun j => ?_) i
 · exact upper_marked_values hy hp he hz
 · change upperPositive _ _ _ _ (-1-(y-tangentSlope y*v)) z j = _
   rw [show -1-(y-tangentSlope y*v)=(-1-y)+tangentSlope y*v by ring]
   exact upper_common_line _ _ _ _ _ _ _ j

/-- A real compensation shape with positive layer guards, exactly three
finite simple positions, and a genuine analytic contact. Along the contact
the derivative is the common upper line in all five coefficients; at all
allowed positions the original reciprocal lower equations reconstruct unique
arms (separate theorem), and the same five upper line values hold. -/
theorem five_interpolants_on_true_germ :
 ∃ y ∈ Ioo lo hi, Phi y=0 ∧ 0<solalpha y ∧ sollambda y<0 ∧ 0<solell y ∧
 0<1+(77/9)*sollambda y ∧
 (∀ v z, (v=0 ∨ finiteTest y v⁻¹=0) → reciprocalRows v (y-tangentSlope y*v) z=(0,0) →
   ∀ i : Fin 5, upperFive (solalpha y) (sollambda y) (solell y) v (y-tangentSlope y*v) z i = intercept y i+v*gradient y i) ∧
 ∃ Y Z : ℝ→ℝ, AnalyticAt ℝ Y 0 ∧ AnalyticAt ℝ Z 0 ∧ Y 0=y ∧ Z 0=zeroArm y ∧
 (∀ᶠ v in 𝓝 (0:ℝ),reciprocalRows v (Y v) (Z v)=(0,0)) ∧
 (∀ i : Fin 5, upperFive (solalpha y) (sollambda y) (solell y) 0 (Y 0) (Z 0) i=intercept y i ∧
 HasDerivAt (fun v => upperFive (solalpha y) (sollambda y) (solell y) v (Y v) (Z v) i) (gradient y i) 0) := by
 obtain ⟨y,hy,hp,_⟩:=phi_unique
 obtain ⟨a,l,e,d⟩:=upper_solution_guards hy
 obtain ⟨Y,Z,ym,zm,ay,az,vy,g,_⟩:=true_lower_germ hp
 refine ⟨y,hy,hp,a,l,e,d,fun _ _ he hz i => upperFive_values hy hp he hz i,Y,Z,ay,az,ym,zm,g,?_⟩
 intro i
 have h0 : upperFive (solalpha y) (sollambda y) (solell y) 0 (Y 0) (Z 0) i=intercept y i := by
   have h := g.self_of_nhds
   rw [ym] at h ⊢
   simpa using upperFive_values (v:=0) (z:=Z 0) hy hp (Or.inl rfl) (by simpa using h) i
 refine ⟨h0,?_⟩
 refine Fin.cases ?_ (fun j => ?_) i
 · exact (all_constant_jets hy hp ym vy g).2
 · have hx : HasDerivAt (fun v : ℝ => -1-Y v) (tangentSlope y) 0 := by
     simpa only [neg_neg] using vy.const_sub (-1:ℝ)
   exact upper_true_jet (Z:=Z) (A:=-1-y) hx _ _ _ j
#print axioms five_interpolants_on_true_germ
end
end StructureCompetition.Physical45.CompensationRoots
