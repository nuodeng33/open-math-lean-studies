module

public import SignBudget.ChebSeven

@[expose] public section

/-!
# The top coefficient at the seventh-order scale

After inversion of the top coefficient, the boundary form is a linear
functional on the cut coefficients. It annihilates both free directions
in the limiting degree-fifteen polynomial. Its constant value is nonzero.
-/

set_option autoImplicit false
open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Four

private theorem scaled_infinity (w : ℕ → ℝ) :
    scaled w 1 0 = 32768*(w 7 + 4*w 9 + 10*w 11 + 20*w 13 + 35*w 15) := by
  unfold scaled
  ring

theorem remainder7_infinity (b c : ℝ) :
    scaled (remainder7 b c).coeff 1 0 = -20971520/429 := by
  rw [scaled_infinity]
  have hid : ((X:Poly)^2-1)^7*(C b*X+C c) =
      C b*(X^15 - C 7*X^13 + C 21*X^11 - C 35*X^9 +
        C 35*X^7 - C 21*X^5 + C 7*X^3-X) +
      C c*(X^14 - C 7*X^12 + C 21*X^10 - C 35*X^8 +
        C 35*X^6 - C 21*X^4 + C 7*X^2-1) := by
    simp only [map_ofNat]
    ring
  norm_num [remainder7,hid,hermite,coeff_add,coeff_sub,coeff_C_mul,
    coeff_X_pow,coeff_X,coeff_one]
  ring

theorem top7_bounded {b c : ℝ} (P : ℕ → Poly)
    (hp : ∀ n, Feasible 4 (P n))
    (hc : Tendsto (fun n j => (cut (P n)).coeff j) atTop
      (𝓝 (remainder7 b c).coeff)) :
    ∃ K : ℝ, ∀ n, |(P n).coeff 16| ≤ K := by
  let A (n : ℕ) := (P n).coeff 16
  have ht : Tendsto (fun y : ℕ × ℝ => ((fun j => (cut (P y.1)).coeff j), (1:ℝ), y.2))
      (atTop ×ˢ 𝓝 (0:ℝ)) (𝓝 ((fun j => (remainder7 b c).coeff j),(1:ℝ),(0:ℝ))) :=
    (hc.comp tendsto_fst).prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  have hne : scaled (remainder7 b c).coeff 1 0 ≠ 0 := by
    rw [remainder7_infinity]
    norm_num
  have hf : ∀ᶠ y : ℕ × ℝ in atTop ×ˢ 𝓝 (0:ℝ), scaled (cut (P y.1)).coeff 1 y.2 ≠ 0 :=
    ((scaled_continuous.tendsto _).comp ht).eventually_ne hne
  obtain ⟨f,hf',g,hg,hfg⟩ := eventually_prod_iff.mp hf
  obtain ⟨r,hr,hg'⟩ := Metric.eventually_nhds_iff.mp hg
  have he : ∀ᶠ n in atTop, |A n| ≤ r⁻¹ := by
    filter_upwards [hf'] with n hn
    by_contra! h
    have hA : 0 < |A n| := (inv_pos.mpr hr).trans h
    have ha := abs_pos.mp hA
    have hsmall : dist (A n)⁻¹ (0:ℝ) < r := by
      rw [Real.dist_eq,sub_zero,abs_inv]
      simpa only [inv_inv] using (inv_lt_inv₀ hA (inv_pos.mpr hr)).mpr h
    have hzero := scaled_eq (P n) (A n)⁻¹
    rw [necessary (hp n),mul_zero,←show A n = (P n).coeff 16 from rfl,inv_mul_cancel₀ ha] at hzero
    exact hfg hn (hg' hsmall) ((mul_eq_zero.mp hzero).resolve_left (inv_ne_zero ha))
  obtain ⟨K,hK⟩ := (isBoundedUnder_of_eventually_le he).bddAbove_range
  exact ⟨K,fun n => hK (mem_range_self n)⟩

private theorem scaled_finite (b c a : ℝ) :
    scaled (remainder7 b c).coeff a 1 = obstructionAt (C a * Z + remainder7 b c) := by
  have hh : (C a * Z + remainder7 b c).coeff 16 = a := by
    rw [coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
        ((remainder7_deg b c).trans_lt (by decide : 15 < 16))]
    norm_num [Z,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_one]
  have hc : cut (C a * Z + remainder7 b c) = remainder7 b c := by
    rw [cut,hh,add_sub_cancel_left]
  simpa only [hc,hh,one_mul,one_pow] using scaled_eq (C a * Z + remainder7 b c) 1

theorem top7_limit {b c : ℝ} (P : ℕ → Poly)
    (hp : ∀ n, Feasible 4 (P n))
    (hc : Tendsto (fun n j => (cut (P n)).coeff j) atTop
      (𝓝 (remainder7 b c).coeff)) :
    ∃ a : ℝ, obstructionAt (C a * Z + remainder7 b c) = 0 := by
  obtain ⟨K,hK⟩ := top7_bounded P hp hc
  have hk (n : ℕ) : (P n).coeff 16 ∈ Icc (-K) K := abs_le.mp (hK n)
  obtain ⟨a,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq hk
  refine ⟨a,?_⟩
  rw [←scaled_finite]
  have ht := (hc.comp hφ.tendsto_atTop).prodMk_nhds
    (ha.prodMk_nhds (tendsto_const_nhds (x := (1:ℝ))))
  apply tendsto_nhds_unique_of_eventuallyEq
    ((scaled_continuous.tendsto _).comp ht) tendsto_const_nhds
  refine Eventually.of_forall fun n => ?_
  change scaled (cut (P (φ n))).coeff ((P (φ n)).coeff 16) 1 = 0
  simpa only [one_mul,one_pow,necessary (hp (φ n))] using scaled_eq (P (φ n)) 1

end SignBudget.Four
