import Ch4.TaylorBranches
import DropUnion.TaylorSphereLimits

/-! The target at parameter t is X^32 + t^31 P(X/t). The following
identities hold for every monic polynomial of degree 31, including
polynomials with nonzero low coefficients. -/
namespace MultiplicationBudget.DropUnion.LowFlags
open MatrixCertificates.Dyadic Polynomial Metric Filter Topology
noncomputable section

def curve (P : ℝ[X]) (t : ℝ) : V 33 :=
  fun k => if k.val = 32 then 1 else P.coeff k.val * t ^ (31-k.val)

def target (P : ℝ[X]) (t : ℝ) := X^32 + C (t^31) * P.comp (C t⁻¹ * X)

theorem curve_center {P : ℝ[X]} (hP : P.Monic) (hd : P.natDegree = 31) :
    curve P 0 = center := by
  have h31 : P.coeff 31 = 1 := by rw [←hd];exact hP
  funext i
  by_cases h : i.val = 32
  · simp [curve,center,h]
  by_cases h' : i.val = 31
  · simp [curve,center,h',h31]
  have hp : 31-i.val ≠ 0 := by omega
  simp [curve,center,h,h',zero_pow hp]

theorem curve_tendsto {P : ℝ[X]} (hP : P.Monic) (hd : P.natDegree = 31) :
    Tendsto (curve P) (𝓝 (0:ℝ)) (𝓝 center) := by
  rw [←curve_center hP hd]
  have h : Continuous (curve P) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i.val = 32
    · simp only [curve,hi,↓reduceIte]
      exact continuous_const
    simp only [curve,hi,↓reduceIte]
    exact continuous_const.mul (continuous_id.pow _)
  exact h.tendsto _

theorem target_coeff {P : ℝ[X]} (hd : P.natDegree = 31)
    {t : ℝ} (ht : t ≠ 0) (i : Fin 33) :
    (target P t).coeff i.val = curve P t i := by
  rw [target,coeff_add,coeff_X_pow,coeff_C_mul,coeff_comp_C_mul_X,curve]
  by_cases hi : i.val=32
  · rw [ite_eq_left hi,ite_eq_left hi,coeff_eq_zero_of_natDegree_lt (by omega)]
    ring
  rw [ite_eq_right hi,ite_eq_right hi,pow_sub₀ _ ht (by omega),inv_pow]
  ring

theorem coefficient_ext (f g : ℝ[X])
    (h : ∀ i : Fin 33, f.coeff i.val = g.coeff i.val)
    (hf : f.natDegree ≤ 32) (hg : HasCap 32 g) : f = g := by
  ext k
  by_cases hk : k < 33
  · exact h ⟨k,hk⟩
  have hm : 32 < k := by omega
  exact (coeff_eq_zero_of_natDegree_lt (hf.trans_lt hm)).trans (hg k hm).symm

theorem realizes {s : Rank32.Shape} {d : Cubic32.Box} {G : V 33 → V 33}
    {P : ℝ[X]} (hd : P.natDegree = 31) {t : ℝ} (ht : t ≠ 0)
    (hb : branch s d G (curve P t)) :
    Rank32.wire s (fun j => C (Cubic32.par d (G (curve P t)) j)) X = target P t := by
  let p := Cubic32.par d (G (curve P t))
  refine coefficient_ext _ _ ?_ (Rank32.wire_degree s p) ?_
  · intro i
    have htgt := target_coeff hd ht i
    have hchart := congrFun hb.2.1 i
    have hread := chartShape_actual s p i
    exact hread.symm.trans (hchart.trans htgt.symm)
  intro k hk
  have hm : P.natDegree < k := by omega
  rw [target,coeff_add,coeff_X_pow,coeff_C_mul,coeff_comp_C_mul_X,coeff_eq_zero_of_natDegree_lt hm]
  simp [show k ≠ 32 by omega]

theorem rescaled_target (P : ℝ[X]) {t : ℝ} (ht : t ≠ 0) :
    (t^31)⁻¹ • (target P t).comp (C t * X) = P + C t * X^32 := by
  have he : (P.comp (C t⁻¹ * X)).comp (C t * X) = P := by
    rw [comp_assoc,mul_comp,C_comp,X_comp,←mul_assoc,←map_mul,inv_mul_cancel₀ ht,
      map_one,one_mul,comp_X]
  rw [target,add_comp,pow_comp,X_comp,mul_comp,C_comp,he,mul_pow,←C_pow,
    Polynomial.smul_eq_C_mul,mul_add,←mul_assoc,←mul_assoc,←map_mul,←map_mul]
  rw [show t^32 = t^31 * t by ring,inv_mul_cancel_left₀ (pow_ne_zero 31 ht),
    inv_mul_cancel₀ (pow_ne_zero 31 ht),map_one,one_mul,add_comm]

theorem actual_inverse_path (s : Rank32.Shape) {P : ℝ[X]}
    (hP : P.Monic) (hd : P.natDegree = 31) :
    ∃ (d : Cubic32.Box) (G : V 33 → V 33),
      (∀ᶠ t in 𝓝 (0:ℝ), branch s d G (curve P t) ∧
        allInitialRows s (Cubic32.par d (G (curve P t)))) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℝ),
        let p := Cubic32.par d (G (curve P t))
        Rank32.wire s (fun j => C (p j)) X = target P t ∧
        (t^31)⁻¹ • (Rank32.wire s (fun j => C (p j)) X).comp (C t * X) =
          P + C t * X^32) := by
  obtain ⟨d,δ,G,hδ,hG⟩ := three_regular_branches s
  have near : ∀ᶠ y in 𝓝 center, y ∈ ball center δ := ball_mem_nhds center hδ
  have h := ((curve_tendsto hP hd).eventually near).mono fun _ ht => hG _ ht
  refine ⟨d,G,h,?_⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h' ht
  have he := realizes hd ht h'.1
  exact ⟨he,by rw [he];exact rescaled_target P ht⟩

#print axioms curve
#print axioms target
#print axioms curve_center
#print axioms curve_tendsto
#print axioms target_coeff
#print axioms coefficient_ext
#print axioms realizes
#print axioms rescaled_target
#print axioms actual_inverse_path
end
end MultiplicationBudget.DropUnion.LowFlags
