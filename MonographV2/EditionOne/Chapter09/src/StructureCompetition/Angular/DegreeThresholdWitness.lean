module
public import StructureCompetition.Angular.SexticLongOutputs
public import StructureCompetition.Angular.RadialDegree

/-! Original degree conclusion of ANGULAR, Introduction/§3. A proper
surjective homogeneous pair of degree 6+2j realizes a strict stable error
on the unit sphere of *every* real norm. The lower bound is proved for
the actual presentation and not inferred from a dimension count. -/
@[expose] public section
namespace StructureCompetition.Angular
open Real Set Filter Topology
noncomputable section

theorem sextic_all_even_degrees (j : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ g : ℂ → ℂ, Planar (6+2*j) g ∧ IsProperMap g ∧ Function.Surjective g ∧
      (∀ z, g z = (normQuad z)^j * sextic η z) ∧
      (∀ N : RealNorm ℂ,
        0 < W_M (WithNorm.ofX N ∘ g) (Metric.sphere (0:WithNorm N) 1) 1) := by
  obtain ⟨φ,h⟩ := six_exists hη
  obtain ⟨g,hg,he,hr⟩ := (sextic_planar η).radial_extend j
  have hl : Lift g φ 0 := by
    refine ⟨?_,h.analytic,?_,h.half⟩
    · intro t; rw [hr]; exact h.regular t
    · intro t; rw [hr]; exact h.value t
  have hd : 0 < 6+2*j := by omega
  have hs := (hl.zero_winding_iff hg hd).2 h.threshold.2.ge
  have map : MapData (6+2*j) g φ 0 := ⟨hl,hg,hd,hs⟩
  have sh := ((euclidean_criterion h.data).mp (sextic_one_positive hη)).2
  exact ⟨g,hg,(hg.proper_iff hd).2 hl.regular,hs,he,
    fun N => (angular_criterion map N).1.mpr ⟨rfl,h.threshold.2,sh⟩⟩

/-- The smallest degree in the original Euclidean stable single-menu
problem is six, and it is attained; every possible degree is even. -/
theorem least_positive_stable_degree :
    IsLeast {d : ℕ | ∃ f : ℂ → ℂ, Planar d f ∧ 0<d ∧ IsProperMap f ∧
      Function.Surjective f ∧ 0<W_M f (Metric.sphere (0:ℂ) 1) 1} 6 := by
  constructor
  · obtain ⟨φ,h⟩ := six_exists (by norm_num : (0:ℝ)<1)
    exact ⟨sextic 1,sextic_planar _,by decide,((sextic_planar _).proper_iff (by decide)).2 h.regular,
      h.onto,sextic_one_positive (by norm_num)⟩
  intro d hd
  obtain ⟨f,hf,hd,hp,hs,he⟩ := hd
  exact (degree_six_necessary hf hd hp hs (isCompact_sphere ..)
    (NormedSpace.sphere_nonempty.mpr zero_le_one) he).1

/-- For each *fixed arbitrary real norm*, the exact set of possible common
degrees is the even integers at least six. Both coordinate homogeneity
and proper surjectivity stay explicit. -/
theorem positive_stable_degree_iff (N : RealNorm ℂ) (d : ℕ) :
    (∃ f : ℂ → ℂ, Planar d f ∧ 0<d ∧ IsProperMap f ∧ Function.Surjective f ∧
      0 < W_M (WithNorm.ofX N ∘ f) (Metric.sphere (0:WithNorm N) 1) 1) ↔
    6 ≤ d ∧ Even d := by
  constructor
  · rintro ⟨f,hf,hd,hp,hs,he⟩
    obtain ⟨φ,ν,h⟩ := hf.map_data hd hp hs
    obtain ⟨rfl,hA,hshort⟩ := (angular_criterion h N).1.mp he
    exact h.six_le hf hd hs
  · rintro ⟨hd,⟨k,hk⟩⟩
    have hdeg : d = 6+2*(k-3) := by omega
    obtain ⟨g,hg,hp,hs,_,he⟩ := sextic_all_even_degrees (k-3) (by norm_num : (0:ℝ)<1)
    exact ⟨g,hdeg ▸ hg,by omega,hp,hs,he N⟩

#print axioms positive_stable_degree_iff
#print axioms sextic_all_even_degrees
#print axioms least_positive_stable_degree
end
end StructureCompetition.Angular
