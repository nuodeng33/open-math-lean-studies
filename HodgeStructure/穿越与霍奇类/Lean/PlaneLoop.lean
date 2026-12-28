import DoublePlane

/-!
Both lifted arcs lie on Z = 0 and U = Y³.  Their initial frame is the pole.
The terminal frames differ by a primitive cube root of unity, so equivariance
forces all three occupied sectors. At the pole they persist until price one.
-/

noncomputable section
open scoped unitInterval Classical
open RootPassage

namespace DoublePlane

private def arcX (u : I) : ℝ := Real.sqrt (1 - (u : ℝ)^2)

private theorem arcX_nonneg (u : I) : 0 ≤ arcX u := Real.sqrt_nonneg _

private theorem arcX_sq (u : I) : arcX u ^ 2 + (u : ℝ)^2 = 1 := by
  have h : 0 ≤ 1 - (u : ℝ)^2 := by nlinarith [u.property.1, u.property.2]
  rw [arcX, Real.sq_sqrt h]
  ring

private theorem arcX_cont : Continuous arcX := by
  unfold arcX
  fun_prop

private def arc (a : ℂ) (ha : ‖a‖ = 1) (u : I) : Base :=
  ⟨((arcX u : ℂ), a * (u : ℝ), 0, (a * (u : ℝ))^3), by
    constructor
    · change ‖(arcX u : ℂ)‖^2 + ‖a * (u : ℝ)‖^2 + ‖(0 : ℂ)‖^2 = (1 : ℝ)
      rw [norm_mul, ha, one_mul, Complex.norm_of_nonneg (arcX_nonneg u),
        Complex.norm_of_nonneg u.property.1, norm_zero, zero_pow (by decide : 2 ≠ 0),
        add_zero, arcX_sq]
    · change ((a * (u : ℝ))^3)^2 = (arcX u : ℂ)^5 * 0 + (a * (u : ℝ))^6 + 0^6
      ring⟩

private theorem arc_cont (a : ℂ) (ha : ‖a‖ = 1) : Continuous (arc a ha) := by
  have hx : Continuous (fun u : I => (arcX u : ℂ)) :=
    Complex.continuous_ofReal.comp arcX_cont
  have hy : Continuous (fun u : I => a * (u : ℝ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtypeVal)
  exact (hx.prodMk (hy.prodMk (continuous_const.prodMk (hy.pow 3)))).subtype_mk _

private theorem arc_zero (a : ℂ) (ha : ‖a‖ = 1) : arc a ha 0 = pole := by
  apply Subtype.ext
  simp [arc, arcX, pole]

private theorem arc_one (a : ℂ) (ha : ‖a‖ = 1) :
    (arc a ha 1).val = rotate a (arc 1 norm_one 1).val := by
  simp [arc, rotate, arcX]

private def arcValue (u : I) : ℝ := arcX u ^ 3 + 3 / 4 * (u : ℝ)^3

private theorem arcValue_lower (u : I) : (3 : ℝ) / 5 ≤ arcValue u := by
  let x := arcX u
  let y := (u : ℝ)
  have hx : 0 ≤ x := arcX_nonneg u
  have hy : 0 ≤ y := u.property.1
  have hxy : x^2 + y^2 = 1 := arcX_sq u
  have hlin : x + 4 / 3 * y ≤ 5 / 3 := by
    nlinarith only [hxy, sq_nonneg (4*x - 3*y), sq_nonneg (3*x + 4*y - 5)]
  have hm : 1 ≤ (x^3 + 3 / 4 * y^3) * (x + 4 / 3 * y) := by
    nlinarith only [congrArg (fun t : ℝ => t^2) hxy,
      mul_nonneg (mul_nonneg hx hy) (sq_nonneg (4*x - 3*y))]
  have hv : 0 ≤ x^3 + 3 / 4 * y^3 := by positivity
  change (3 : ℝ) / 5 ≤ x^3 + 3 / 4 * y^3
  nlinarith only [hm, mul_nonneg hv (sub_nonneg.mpr hlin)]

private def arcRoot (u : I) : ℂ := ((arcValue u ^ (3 : ℝ)⁻¹ : ℝ) : ℂ)

private theorem arcRoot_cont : Continuous arcRoot := by
  have hv : Continuous arcValue := by
    unfold arcValue
    exact (arcX_cont.pow 3).add (continuous_const.mul (continuous_subtypeVal.pow 3))
  exact Complex.continuous_ofReal.comp
    ((Real.continuous_rpow_const (q := (3 : ℝ)⁻¹) (by positivity)).comp hv)

private theorem arcRoot_zero : arcRoot 0 = 1 := by
  simp [arcRoot, arcValue, arcX]

private theorem arcRoot_pow (u : I) : arcRoot u ^ 3 = (arcValue u : ℂ) := by
  have h : 0 ≤ arcValue u := by linarith [arcValue_lower u]
  rw [arcRoot, ← Complex.ofReal_pow]
  exact congrArg Complex.ofReal (Real.rpow_inv_natCast_pow h (by decide : (3 : ℕ) ≠ 0))

private theorem arc_P (a : ℂ) (ha : ‖a‖ = 1) (hp : a^3 = 1) (u : I) :
    P (arc a ha u) = arcRoot u ^ 3 := by
  rw [arcRoot_pow]
  simp only [P, X, Y, arc, arcValue, mul_pow, hp, one_mul, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]

private theorem arc_occupied {s t : ℝ} {A : Base × I → Finset ℂ}
    (hA : Stable A)
    (he : ∀ p, ∀ z ∈ A p, ‖z^3 - P p.1‖ ≤ price s t p.2)
    (hs : s < (3 : ℝ) / 5) (a : ℂ) (ha : ‖a‖ = 1) (hp : a^3 = 1) :
    occupied 3 (A (pole, 0)) 1 = occupied 3 (A (arc a ha 1, 0)) (arcRoot 1) := by
  let f : I → Base × I := fun u => (arc a ha u, 0)
  have hf : Continuous f := (arc_cont a ha).prodMk continuous_const
  have hb : ∀ u, ∀ z ∈ A (f u), ‖z^3 - arcRoot u ^ 3‖ < ‖arcRoot u ^ 3‖ := by
    intro u z hz
    have h := he (f u) z hz
    change ‖z^3 - P (arc a ha u)‖ ≤ price s t 0 at h
    rw [arc_P a ha hp, price_zero] at h
    apply h.trans_lt
    rw [arcRoot_pow, Complex.norm_of_nonneg (by linarith [arcValue_lower u] : 0 ≤ arcValue u)]
    exact hs.trans_le (arcValue_lower u)
  have h := occupied_constant (by decide : 0 < 3) (hA.comp hf) arcRoot_cont hb 0 1
  simpa only [f, arc_zero, arcRoot_zero] using h

/-- Any continuous equivariant family started below 3/5 still has at least
three distinct outputs at the final budget, provided it is below one. -/
theorem lower {s t : ℝ} {n : ℕ} (hst : s ≤ t) (hs : s < (3 : ℝ) / 5)
    (ht : t < 1) (ha : Serves s t n) : 3 ≤ n := by
  obtain ⟨A, hA, hr, hne, he, hc⟩ := ha
  have hstable := (stable_iff_hausdorff hne).mpr hA
  let a := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
  have hp : IsPrimitiveRoot a 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have ha3 := hp.pow_eq_one
  have ha1 : ‖a‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg a) (by decide : (3 : ℕ) ≠ 0),
      ← norm_pow, ha3, norm_one]
  have h1 := arc_occupied hstable he hs 1 norm_one (one_pow 3)
  have h2 := arc_occupied hstable he hs a ha1 ha3
  have hb : ∀ u : I, ∀ z ∈ A (pole,u), ‖z^3 - (1 : ℂ)^3‖ < ‖(1 : ℂ)^3‖ := by
    intro u z hz
    have h := he (pole,u) z hz
    change ‖z^3 - P pole‖ ≤ price s t u at h
    rw [at_pole] at h
    rw [one_pow, norm_one]
    exact (h.trans (price_range hst u).2).trans_lt ht
  have hf : Continuous (fun u : I => (pole,u)) := continuous_const.prodMk continuous_id
  have hv := retain (by decide : 0 < 3) (hstable.comp hf) hb 0 1
  refine le_trans ?_ (hv.trans (hc pole))
  obtain ⟨z,hz⟩ := hne (pole,0)
  have hnz : corrected 3 ((1 : ℂ)^3) z ≠ 0 := by
    intro h
    have hpow := corrected_pow (by decide : 0 < 3) (hb 0 z hz)
    rw [h] at hpow
    norm_num at hpow
  refine orbit_bound
    (Finset.mem_image_of_mem (fun w => corrected 3 ((1 : ℂ)^3) w / 1) hz)
    (div_ne_zero hnz one_ne_zero) hp ?_
  intro b hmem
  rw [h1] at hmem
  rw [h2, hr _ _ a ha1 (arc_one a ha1) 0]
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hmem
  refine Finset.mem_image.mpr ⟨a*w, Finset.mem_image_of_mem (fun v => a*v) hw, ?_⟩
  simp only [corrected, mul_pow, ha3, one_mul]
  ring

end DoublePlane
