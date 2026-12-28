module
public import StructureCompetition.Angular.CoordinateForms
/-! Complex coordinate multiplication adds real homogeneous degrees.
In particular, multiplication by x²+y² raises degree by two without
changing any point of the unit-circle map (ANGULAR §3, final paragraph). -/
@[expose] public section
namespace StructureCompetition.Angular
open Real Set Filter Topology Polynomial
open scoped Polynomial
noncomputable section
variable {d e : ℕ} {f g : ℂ → ℂ}

theorem Planar.coordinate_mul (hf : Planar d f) (hg : Planar e g) :
    Planar (d+e) (fun z => f z * g z) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  have hdeg : (p*q).natDegree ≤ d+e := (natDegree_mul_le ..).trans (Nat.add_le_add hp hq)
  refine ⟨p*q,hdeg,?_⟩
  funext z
  let F := fun w => evaluate d p w * evaluate e q w
  let G := evaluate (d+e) (p*q)
  have he (w : ℂ) (hw : w.re ≠ 0) : F w = G w := by
    simp only [F,G,evaluate_chart hp hw,evaluate_chart hq hw,evaluate_chart hdeg hw,
      eval_mul,pow_add]
    ring
  by_cases hz : z.re ≠ 0
  · exact he z hz
  have h0 : z.re=0 := by simpa using hz
  have cf : Continuous F := (evaluate_continuous ..).mul (evaluate_continuous ..)
  have cg : Continuous G := evaluate_continuous ..
  have ht : Tendsto (fun t : ℝ => z+(t:ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have cont : Continuous (fun t : ℝ => z+(t:ℂ)) := continuous_const.add Complex.continuous_ofReal
    simpa using (cont.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply tendsto_nhds_unique_of_eventuallyEq ((cf.tendsto z).comp ht) ((cg.tendsto z).comp ht)
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t htp
  exact he (z+(t:ℂ)) (by simpa [h0] using (ne_of_gt htp))

def normQuad (z : ℂ) : ℂ := (z.re : ℂ)^2+(z.im : ℂ)^2

theorem normQuad_planar : Planar 2 normQuad := by
  have h₁ := Planar.monomial (j:=0) 2 1 (by decide)
  have h₂ := Planar.monomial (j:=2) 2 1 (by decide)
  change Planar 2 (fun z : ℂ => (z.re:ℂ)^2+(z.im:ℂ)^2)
  simpa using h₁.add h₂

theorem normQuad_unit (t : ℝ) : normQuad (ray t)=1 := by
  simp only [normQuad,ray_re,ray_im]
  norm_cast
  linarith only [Real.sin_sq_add_cos_sq t]

theorem Planar.radial_extend (hf : Planar d f) (j : ℕ) :
    ∃ g : ℂ → ℂ, Planar (d+2*j) g ∧ (∀ z, g z = (normQuad z)^j*f z) ∧
      (∀ t, g (ray t)=f (ray t)) := by
  induction j with
  | zero =>
    exact ⟨f,by simpa using hf, by simp,by simp⟩
  | succ j ih =>
    obtain ⟨g,hg,he,hr⟩ := ih
    refine ⟨fun z => g z*normQuad z,?_,?_,?_⟩
    · convert hg.coordinate_mul normQuad_planar using 1
    · intro z; dsimp only; rw [he,pow_succ]; ring
    · intro t; simp only [hr,normQuad_unit,mul_one]

#print axioms Planar.coordinate_mul
#print axioms Planar.radial_extend
end
end StructureCompetition.Angular
