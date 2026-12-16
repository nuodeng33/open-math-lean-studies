import MAISO4ChartWinner
/-! # The fixed-q optimal-value expansion and the analytic extension obstruction -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform
variable {q K : ℝ} {r : ℕ → ℝ} {x : ℕ → Chart} {p : Chart}

theorem Approach.cubic (h : Admissible q K) (t : Approach q r x p) :
    floorC q 0 p = beta q := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := t.selected h
  have hc : capCorrection q 0 p = 0 := by simp [capCorrection,bend,h₀,h₁,h₂]
  have ht : correction q 0 p = -(p 7)*(p 5+p 6)^2 := by
    simp only [correction,bend,h₀,h₁,h₂,zero_mul,mul_zero,add_zero,sub_zero,mul_one]
    field_simp [h.pos.ne']
  rw [floorC,hc,lower,ht,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,ripple_zero,
    ←winner_third h.toRegular,thirdTerm,J]
  simp only [zero_mul,add_zero,one_pow]
  ring

theorem Approach.limit (h : Admissible q K) (t : Approach q r x p) :
    Tendsto (fun i => (P q (1-r i^2)-P q 1-alpha q*r i^2)/r i^3) atTop (𝓝 (beta q)) := by
  have hl : Tendsto (fun i => floorC q (r i) (x i)) atTop (𝓝 (beta q)) := by
    rw [←t.cubic h]
    exact ((t.lower_tends h).add ((tendsto_pi_nhds.mp t.toPoint 7).const_mul (alpha q))).add
      (t.capshift_limit.const_mul (rate q))
  have hu := (upper_limit h).comp t.toCap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [t.inside h] with i hi
    apply (le_div_iff₀ (pow_pos (t.hyp i).pos 3)).mpr
    linarith only [(t.hyp i).floor h hi]
  · filter_upwards [t.toCap.eventually (path_envelope h)] with i hi
    change _ ≤ upper q K (r i) (turn q (r i))
    apply (div_le_iff₀ (pow_pos (t.hyp i).pos 3)).mpr
    linarith only [hi]

theorem expansion (h : Admissible q K) : Expansion (P q) (P q 1) (alpha q) (beta q) := by
  intro s hs
  change ∀ᶠ r in small, (P q (1-r^2)-P q 1-alpha q*r^2)/r^3 ∈ s
  by_contra ht
  obtain ⟨r,x,p,t,hx⟩ := extract h (not_eventually.mp ht)
  obtain ⟨i,hi⟩ := ((t.limit h).eventually hs).exists
  exact hx i hi

theorem expansion_left (h : Admissible q K) :
    Tendsto (fun c : ℝ => (P q c-P q 1-alpha q*(1-c))/(Real.sqrt (1-c))^3)
      (𝓝[<] 1) (𝓝 (beta q)) := by
  have hs : Tendsto (fun c : ℝ => Real.sqrt (1-c)) (𝓝[<] 1) small := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous (fun c : ℝ => Real.sqrt (1-c)) := by fun_prop
      simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio 1))
    · filter_upwards [self_mem_nhdsWithin] with c hc
      exact Real.sqrt_pos.mpr (sub_pos.mpr hc)
  have he := expansion h
  unfold Expansion at he
  refine (he.comp hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  simp only [Function.comp_apply,Real.sq_sqrt (sub_nonneg.mpr (show c < 1 from hc).le),
    sub_sub_cancel]

theorem fixed_density :
    (∀ᶠ q in small, 0 < q ∧ q < 1 ∧ 0 < alpha q ∧ 0 < beta q ∧
       Tendsto (fun c : ℝ => (P q c-P q 1-alpha q*(1-c))/(Real.sqrt (1-c))^3)
         (𝓝[<] 1) (𝓝 (beta q)) ∧ ¬ Extension (P q)) ∧
    Tendsto (fun q => alpha q/q) small (𝓝 (1/3)) ∧
    Tendsto (fun q => beta q/q^2) small (𝓝 (Real.sqrt 2/8)) := by
  refine ⟨?_,alpha_limit,beta_limit⟩
  obtain ⟨K,hK⟩ := admissible
  filter_upwards [hK] with q h
  exact ⟨h.hq,by linarith [h.hu],h.kpos,h.hd,expansion_left h,obstruction (expansion h) h.hd.ne'⟩

#print axioms Approach.limit
#print axioms expansion
#print axioms fixed_density

end
end MAIS.O4.Endpoint
