import ParityChartPolyHalf

/-! The closed weak cuts come from both original half-step masks;
they are used only after proving exact agreement with strict guards a.e. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern

def planarGate (b : OrthonormalBasis (Fin 3) ℝ E3) (i : Site) : Plane →L[ℝ] ℝ :=
  hcov b (siteN i)

theorem planarGate_apply (b : OrthonormalBasis (Fin 3) ℝ E3) (i : Site) (x : Plane) :
    planarGate b i x = g (planeH b x) i := by
  rw [planarGate,hcov_apply,show planeE b x = hiddenE (planeH b x) by simp [planeH],gate_as_inner]

theorem planarGate_linear (b : OrthonormalBasis (Fin 3) ℝ E3) (i : Site) (x : Plane) :
    planarGate b i x=guardA b i*x.1+guardB b i*x.2 := by
  rw [planarGate,hcov_apply,planeE,inner_add_right,real_inner_smul_right,real_inner_smul_right,guardA,guardB]
  ring

def guardSign (m : Choice) (i : Site) : ℝ := if i∈pattern m then 1 else -1

def posCov (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (i : Site) : HPlane →L[ℝ] ℝ :=
  guardSign m i • (planarGate b i).comp (ContinuousLinearMap.snd ℝ ℝ Plane)

def negCov (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (i : Site) : HPlane →L[ℝ] ℝ :=
  (planarGate b i).comp ((ContinuousLinearMap.snd ℝ ℝ Plane) +
    (ContinuousLinearMap.fst ℝ ℝ Plane).smulRight (fixedGradient b m))

def weakCovectors (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) : Set (HPlane →L[ℝ] ℝ) :=
  posCov b m '' {i | H i=0} ∪ negCov b m '' {i | H i=0}

def weakGuard (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (x : Plane) :=
  ∀ l ∈ weakCovectors b m, 0≤l (hpoint x)

theorem weakGuard_iff (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (x : Plane) :
    weakGuard b m x ↔
      (∀ i, H i=0 → 0≤guardSign m i * planarGate b i x) ∧
      (∀ i, H i=0 → 0≤planarGate b i (x+fixedGradient b m)) := by
  constructor
  · intro h
    exact ⟨fun i hi => h _ (.inl ⟨i,hi,rfl⟩),fun i hi => by
      simpa [negCov,hpoint] using h (negCov b m i) (.inr ⟨i,hi,rfl⟩)⟩
  · rintro ⟨h₁,h₂⟩ l (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · exact h₁ i hi
    · simpa [negCov,hpoint] using h₂ i hi

theorem guard_line_ae {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0=unitAxis)
    {i : Site} (hi : H i=0) (c : ℝ) :
    ∀ᵐ x : Plane ∂volume, planarGate b i x+c ≠ 0 := by
  rw [ae_iff]
  have hz (n : ℕ) : (volume : Measure Plane) (guardRectangle (guardA b i) (guardB b i) c 0 n)=0 := by
    apply nonpos_iff_eq_zero.mp
    simpa using actual_guard_strips hb hi c 0 n le_rfl
  apply measure_mono_null _ (measure_iUnion_null hz)
  intro x hx
  have hx' : planarGate b i x+c=0 := by simpa using hx
  obtain ⟨n,hn⟩ := exists_nat_gt (max |x.1| |x.2|)
  have h₁ := (le_max_left |x.1| |x.2|).trans hn.le
  have h₂ := (le_max_right |x.1| |x.2|).trans hn.le
  rw [abs_le] at h₁ h₂
  refine mem_iUnion.mpr ⟨n,h₁,h₂,?_⟩
  rw [planarGate_linear] at hx'
  rw [hx',abs_zero]

theorem weakAgree_ae {η : ℝ} (hη : 0<η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0=unitAxis) (s : ℝ) :
    ∀ᵐ x : Plane ∂volume, ∀ m : OpenMasks b,
      weakGuard b (openChoice m) x ↔ physicalGuards η b openChoice m (0,s,x) := by
  have hz : ∀ᵐ x : Plane ∂volume, ∀ i : Site, H i=0 → planarGate b i x ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : H i=0
    · exact (guard_line_ae hb hi 0).mono (fun x hx (_ : H i=0) => by simpa using hx)
    · exact Filter.Eventually.of_forall (fun x (h : H i=0) => False.elim (hi h))
  have hF : ∀ᵐ x : Plane ∂volume, ∀ m : OpenMasks b, ∀ i : Site, H i=0 →
      planarGate b i (x+fixedGradient b (openChoice m)) ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro m
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : H i=0
    · exact (guard_line_ae hb hi (planarGate b i (fixedGradient b (openChoice m)))).mono
        (fun x hx _ => by rwa [map_add])
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hi h))
  filter_upwards [hz,hF] with x h0 h1 m
  rw [weakGuard_iff,physicalGuards]
  simp only [guardNumerator,one_smul,gradient_fixed hη,zero_smul,add_zero]
  refine and_congr ?_ ?_
  · apply forall_congr'
    intro i
    apply imp_congr_right
    intro hi
    rw [←planarGate_apply]
    by_cases hm : i∈pattern (openChoice m)
    · simp only [guardSign,hm,if_true,one_mul,true_iff]
      exact le_iff_lt_or_eq.trans (or_iff_left (Ne.symm (h0 i hi)))
    · simp only [guardSign,hm,if_false,neg_one_mul,false_iff,not_lt,neg_nonneg]
  · apply forall_congr'
    intro i
    apply imp_congr_right
    intro hi
    rw [←planarGate_apply]
    exact le_iff_lt_or_eq.trans (or_iff_left (Ne.symm (h1 m i hi)))

#print axioms weakAgree_ae


end MAIS.CoinLine.ParityChart
