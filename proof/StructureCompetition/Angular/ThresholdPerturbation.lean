module
public import StructureCompetition.Angular.PerturbationPolynomial

/-! Original ANGULAR §4: every strict stable advantage can be removed by
arbitrarily small coefficient changes, within proper surjective homogeneous
pairs of the same degree. The perturbation is the author's explicit
difference of squared projections, not an unrelated example. -/
@[expose] public section
namespace StructureCompetition.Angular
open Real Set Filter Topology Polynomial
open scoped Polynomial
noncomputable section

theorem MapData.explicit_perturbation {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ}
    (h : MapData d f φ 0) (threshold : amplitude φ = 2*π) :
    ∃ (a b : ℝ) (j : ℕ) (ρ : ℝ), d=2+2*j ∧ φ a=top φ ∧ φ b=bottom φ ∧
      0<ρ ∧ ∀ ε : ℝ, 0<ε → ε<ρ →
        let g := fun z => f z + (ε:ℂ) * angularBump j a b (φ a) z
        IsProperMap g ∧ ∃ ψ, MapData d g ψ 0 ∧ 2*π<amplitude ψ := by
  obtain ⟨⟨b,hb⟩,⟨a,ha⟩⟩ := h.extremes
  have dif : φ a-φ b = 2*π := by simpa only [ha,hb,amplitude] using threshold
  have hne : sin (a-b) ≠ 0 := by
    intro he
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp he
    have hab : a = b+k • π := by rw [zsmul_eq_mul]; linarith only [hk]
    have same := (h.toLift.periodic.zsmul k) b
    rw [←hab] at same
    linarith only [same,dif,Real.pi_pos]
  have gap : 0 < 1-cos (a-b)^2 := by
    linarith only [Real.sin_sq_add_cos_sq (a-b),sq_pos_of_ne_zero hne]
  obtain ⟨hd,ev⟩ := h.six_le h.form h.degree h.onto
  obtain ⟨k,hk⟩ := ev
  let j := k-1
  have he : d=2+2*j := by dsimp [j]; omega
  have rev : Even d := ⟨k,hk⟩
  obtain ⟨ρ,hr,hf⟩ := h.form.uniform_radius h.regular
  refine ⟨a,b,j,ρ,he,ha,hb,hr,?_⟩
  intro ε hε hsmall
  let F := angularBump j a b (φ a)
  let g := fun z => f z + (ε:ℂ)*F z
  change IsProperMap g ∧ ∃ ψ, MapData d g ψ 0 ∧ 2*π<amplitude ψ
  have hF : Planar d F := he ▸ angularBump_planar j a b (φ a)
  have hg := h.form.add (hF.postmul (ε:ℂ))
  have right (t : ℝ) : 0<(g (ray t)/f (ray t)).re := by
    apply small_quotient_right
    have hv : ρ≤‖f (ray t)‖ := by simpa only [ray_norm,one_pow,one_mul] using hf (ray t)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε]
    exact ((mul_le_of_le_one_right hε.le (angularBump_norm j a b (φ a) t)).trans_lt hsmall).trans_le hv
  have rv : ray (φ a)=ray (φ b) := ray_eq_iff.mpr ⟨1,by push_cast; linarith only [dif]⟩
  have ratio (t) (ht : ray (φ a)=ray (φ t)) :
      (g (ray t)/f (ray t)).im =
        ε*(cos (a-t)^2-cos (b-t)^2)/‖f (ray t)‖ := by
    dsimp only [g,F]
    rw [angularBump_ray,←mul_assoc]
    exact bump_endpoint_ratio (h.value t) (h.regular t) ht
  have rise : 0<(g (ray a)/f (ray a)).im := by
    rw [ratio a rfl,sub_self,cos_zero,one_pow,show cos (b-a)=cos (a-b) by rw [←Real.cos_neg (a-b),neg_sub]]
    exact div_pos (mul_pos hε gap) (norm_pos_iff.mpr (h.regular a))
  have fall : (g (ray b)/f (ray b)).im<0 := by
    rw [ratio b rv,sub_self,cos_zero,one_pow]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε (by linarith only [gap]))
      (norm_pos_iff.mpr (h.regular b))
  obtain ⟨ψ,map,amp⟩ := h.toLift.relative_open_amplitude h.form hg h.degree rev right dif rise fall
  exact ⟨(hg.proper_iff h.degree).2 map.regular,ψ,map,amp⟩

theorem normed_error_zero_of_amplitude_gt {d : ℕ} {g : ℂ → ℂ} {ψ : ℝ → ℝ}
    (map : MapData d g ψ 0) (amp : 2*π<amplitude ψ) (N : RealNorm ℂ) :
    W_M (WithNorm.ofX N ∘ g) (Metric.sphere (0:WithNorm N) 1) 1=0 := by
  let K := Metric.sphere (0 : WithNorm N) 1
  let G := WithNorm.ofX N ∘ g
  have d := (angular_criterion map N)
  have ub : ¬0 < W_M G K 1 := fun pos => amp.ne' (d.1.mp pos).2.1
  have hn : K.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have dens := map.target_dense (normChart N).toHomeomorph
  have nc : (stableCore G).Nonempty := by
    by_contra! he
    have empty : stableCore G=∅ := he
    change closure (G '' stableCore G)=univ at dens
    rw [empty,image_empty,closure_empty] at dens
    exact Set.empty_ne_univ dens
  let : Nonempty (ConnectedComponents (stableCore G)) := nc.to_subtype.map Quotient.mk''
  apply le_antisymm (le_of_not_gt ub)
  rw [←d.2.2.1]
  exact W_inf_le_W _ (isCompact_sphere ..) hn (fun i => (stableComponentSet_nonempty G i).image _) le_rfl

/-- End-to-end §4 in the original space of coefficients: for each
fixed norm detecting a strict stable advantage, the coefficient curve
p + εq stays in degree d, converges in *every* coefficient to the
given map, and eventually consists of proper surjections having
zero stable error on every real norm sphere. -/
theorem coefficient_perturbation_removes_advantage {d : ℕ} {f : ℂ → ℂ}
    (hf : Planar d f) (hd : 0<d) (proper : IsProperMap f) (onto : Function.Surjective f)
    (N : RealNorm ℂ)
    (strict : 0<W_M (WithNorm.ofX N ∘ f) (Metric.sphere (0:WithNorm N) 1) 1) :
    ∃ p q : ℂ[X], p.natDegree≤d ∧ q.natDegree≤d ∧ evaluate d p=f ∧
      (∀ i : ℕ, Tendsto (fun ε : ℝ => (p + C (ε:ℂ)*q).coeff i) (𝓝 0) (𝓝 (p.coeff i))) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        let g := evaluate d (p + C (ε:ℂ)*q)
        (p + C (ε:ℂ)*q).natDegree≤d ∧ IsProperMap g ∧ Function.Surjective g ∧
        ∀ M : RealNorm ℂ, W_M (WithNorm.ofX M ∘ g) (Metric.sphere (0:WithNorm M) 1) 1=0 := by
  obtain ⟨φ,ν,map⟩ := hf.map_data hd proper onto
  obtain ⟨rfl,hamp,_⟩ := (angular_criterion map N).1.mp strict
  obtain ⟨a,b,j,ρ,hdeg,_,_,hρ,hε⟩ := map.explicit_perturbation hamp
  obtain ⟨p,hp,ep⟩ := hf
  let F := angularBump j a b (φ a)
  obtain ⟨q,hq,eq⟩ := (show Planar d F from hdeg ▸ angularBump_planar j a b (φ a))
  refine ⟨p,q,hp,hq,ep.symm,?_,?_⟩
  · intro i
    simp only [coeff_add,coeff_C_mul]
    have hc : Continuous (fun ε : ℝ => p.coeff i+(ε:ℂ)*q.coeff i) := by fun_prop
    simpa using hc.tendsto 0
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) (gt_mem_nhds hρ)] with ε he hl
    obtain ⟨hg,ψ,md,amp⟩ := hε ε he hl
    have evalEq : evaluate d (p+C (ε:ℂ)*q) = fun z => f z+(ε:ℂ)*F z := by
      funext z;rw [ep,eq]
      simp only [evaluate,coeff_add,coeff_C_mul,add_mul,Finset.sum_add_distrib,
        mul_assoc,Finset.mul_sum]
    change (p+C (ε:ℂ)*q).natDegree≤d ∧ _
    rw [evalEq]
    refine ⟨(natDegree_add_le ..).trans (max_le hp ((natDegree_C_mul_le ..).trans hq)),hg,md.onto,?_⟩
    exact normed_error_zero_of_amplitude_gt md amp

#print axioms coefficient_perturbation_removes_advantage
#print axioms MapData.explicit_perturbation
#print axioms normed_error_zero_of_amplitude_gt
end
end StructureCompetition.Angular
