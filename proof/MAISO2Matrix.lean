module

public import MAISO2FixedBudget

@[expose] public section

/-! Finite matrix games for §4. The row player minimizes and the
column player maximizes. A weighted response for every nature prior
suffices for a single mixed row, by compact separation. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}

variable {I J : Type} [Fintype I] [Fintype J]

def mixRow (M : J → I → ℝ) (p : J → ℝ) (i : I) := ∑ j, p j * M j i
def rowBounds (M : J → I → ℝ) := {t : ℝ | ∃ p ∈ stdSimplex ℝ J, ∀ i, mixRow M p i ≤ t}
def value (M : J → I → ℝ) := sInf (rowBounds M)

theorem weighted_mix [Nonempty J] (M : J → I → ℝ) (b : I → ℝ)
    (h : ∀ a ∈ stdSimplex ℝ I, ∃ j, (∑ i, a i * M j i) ≤ ∑ i, a i * b i) :
    ∃ p ∈ stdSimplex ℝ J, ∀ i, mixRow M p i ≤ b i := by
  let R := fun p i => mixRow M p i - b i
  let T := R '' stdSimplex ℝ J
  let j₀ := Classical.arbitrary J
  have hn : T.Nonempty := ⟨_,_,single_mem_stdSimplex ℝ j₀,rfl⟩
  have hk : IsCompact T :=
    (isCompact_stdSimplex ℝ J).image (show Continuous R by unfold R mixRow; fun_prop)
  have hc : Convex ℝ T := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ a c ha hc hac
    refine ⟨a • p+c • q,(convex_stdSimplex ℝ J) hp hq ha hc hac,?_⟩
    ext i
    simp only [R,mixRow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
    linear_combination b i*hac
  by_contra hbad
  have hd : Disjoint (Iic (0:I → ℝ)) T := by
    rw [Set.disjoint_left]
    rintro _ hh ⟨p,hp,rfl⟩
    exact hbad ⟨p,hp,fun i => sub_nonpos.mp (hh i)⟩
  obtain ⟨a,ha,hsep⟩ := Sparse.alternative hn hc hk hd
  obtain ⟨j,hj⟩ := h a ha
  have hx := hsep _ ⟨_,single_mem_stdSimplex ℝ j,rfl⟩
  simp [R,mixRow,Pi.single_apply,ite_mul,mul_sub,Finset.sum_sub_distrib] at hx
  exact hj.not_gt hx

theorem matrix_min [Nonempty I] [Nonempty J] (M : J → I → ℝ) :
    IsLeast (rowBounds M) (value M) := by
  let f := fun p => Finset.univ.sup' Finset.univ_nonempty (mixRow M p)
  have hc : Continuous f := by
    unfold f
    exact Continuous.finset_sup'_apply (f:=fun i p => mixRow M p i) Finset.univ_nonempty (fun i _ => by unfold mixRow; fun_prop)
  obtain ⟨p,hp,hm⟩ := (isCompact_stdSimplex ℝ J).exists_isMinOn
    ⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary J)⟩ hc.continuousOn
  have hs : IsLeast (rowBounds M) (f p) := by
    refine ⟨⟨p,hp,fun i => Finset.le_sup' _ (Finset.mem_univ _)⟩,?_⟩
    rintro t ⟨q,hq,h⟩
    exact (hm hq).trans (Finset.sup'_le _ _ (fun i _ => h i))
  rwa [value,hs.csInf_eq]

theorem finite_law [MeasurableSpace J] [MeasurableSingletonClass J] {p : J → ℝ}
    (hp : p ∈ stdSimplex ℝ J) :
    ∃ μ : Measure J, IsProbabilityMeasure μ ∧ ∀ f : J → ℝ,
      Integrable f μ ∧ (∫ j, f j ∂μ) = ∑ j, p j * f j := by
  let m := fun j => ENNReal.ofReal (p j) • Measure.dirac j
  refine ⟨∑ j, m j,?_,?_⟩
  · constructor
    rw [Measure.finsetSum_apply]
    simp only [m,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hp.1 j),hp.2,ENNReal.ofReal_one]
  · intro f
    have hi (j : J) : Integrable f (m j) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨?_,?_⟩
    · exact integrable_finsetSum_measure.mpr (fun j _ => hi j)
    · rw [integral_finsetSum_measure (fun j _ => hi j)]
      simp only [m,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hp.1 _),smul_eq_mul]

#print axioms weighted_mix
#print axioms matrix_min
#print axioms finite_law

theorem weighted_integral [Nonempty J] {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : J → I → ℝ) (p : I → ℝ)
    (r : Ω → I → ℝ) (hi : ∀ i, Integrable (fun w => r w i) μ) (c : ℝ)
    (h : ∀ w, ∃ j, (∑ i, p i*L j i) ≤ ∑ i, p i*(r w i+c)) :
    ∃ j, (∑ i, p i*L j i) ≤ ∑ i, p i*((∫ w, r w i ∂μ)+c) := by
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image (fun j => ∑ i, p i*L j i)
    Finset.univ_nonempty
  let f := fun i w => p i * (r w i+c)
  have hf (i) : Integrable (f i) μ := ((hi i).add (integrable_const c)).const_mul _
  have hu : (∑ i, p i*L j i) ≤ ∑ i, ∫ w, f i w ∂μ := by
    rw [← integral_finsetSum _ (fun i _ => hf i)]
    have hpt (w : Ω) : (∑ i, p i * L j i) ≤ ∑ i, f i w := by
      obtain ⟨k,hk⟩ := h w
      exact (hj k (Finset.mem_univ _)).trans hk
    simpa using integral_mono (integrable_const _) (integrable_finsetSum _ (fun i _ => hf i)) hpt
  refine ⟨j,hu.trans (le_of_eq (Finset.sum_congr rfl ?_))⟩
  intro i _
  unfold f
  rw [integral_const_mul,integral_add (hi i) (integrable_const c)]
  simp

#print axioms weighted_integral

end
end MAIS.O2.Radius
