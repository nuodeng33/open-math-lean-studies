module

public import SignBudget.Smooth

@[expose] public section

/-!
# Existence of rational tables from an endpoint asymptotic

The table uses one rational number for the entire final interval. All
earlier samples may be selected independently. This proof needs no
effective modulus of convergence for the endpoint limit.
-/

set_option autoImplicit false

open Set Filter Topology
noncomputable section
namespace SignBudget.Bell

variable {r t T q c : ℝ}

theorem rational_sample (hr : 1 < r) (ht : 0 < t) :
    ∃ b : ℚ, 0 < b ∧ (b : ℝ)/t ∈ Ioo r⁻¹ r := by
  have hp : 0 < r := by linarith
  have hi : r⁻¹ < r := (inv_lt_one_of_one_lt₀ hr).trans hr
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (mul_lt_mul_of_pos_right hi ht)
  have hpos := (mul_pos (inv_pos.mpr hp) ht).trans hb
  exact ⟨b,by exact_mod_cast hpos,(lt_div_iff₀ ht).mpr hb,(div_lt_iff₀ ht).mpr hb'⟩

theorem rational_mesh (m : ℕ) (hT : 1 < T) :
    ∃ r : ℚ, 1 < r ∧ (r : ℝ)^3*factor m r*(factor m r+((r : ℝ)-1)) < T := by
  let f := fun x : ℝ => x^3*factor m x*(factor m x+(x-1))
  have hf : Continuous f := by unfold f factor; fun_prop
  have h₁ : f 1 < T := by simpa [f,factor] using hT
  have hn : f ⁻¹' (Iio T) ∈ 𝓝 (1 : ℝ) := hf.continuousAt (Iio_mem_nhds h₁)
  obtain ⟨a,b,h,h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h.2
  exact ⟨r,by exact_mod_cast hr,h' ⟨h.1.trans hr,hr'⟩⟩

theorem smoothing_power (m : ℕ) (hr : 1 < r) :
    ∃ D : ℕ, 0 < D ∧ 2*factor m r ≤ r^D ∧ 8*(factor m r)^2 ≤ (r-1)*r^D := by
  have hp : 0 < r-1 := by linarith
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt
    (max (2*factor m r) (8*(factor m r)^2/(r-1))) hr
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hD
  have hn : 0 < D := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at h₁
    linarith [factor_le m hr]
  exact ⟨D,hn,h₁.le,by rw [mul_comm (r-1)];exact ((div_lt_iff₀ hp).mp h₂).le⟩

theorem rational_tail (m : ℕ) (hr : 1 < r) (hc : 0 < c)
    (ht : Tendsto (fun h : ℝ => E m (1-h) / h^q) (𝓝[>] 0) (𝓝 c)) :
    ∃ (J : ℕ) (b : ℚ), 0 < b ∧ ∀ h : ℝ, 0 < h → h ≤ node r J →
      (b : ℝ)*h^q / E m (1-h) ∈ Icc r⁻¹ r := by
  obtain ⟨b,hb,hb'⟩ := rational_sample hr hc
  have he : Tendsto (fun h : ℝ => (b : ℝ) / (E m (1-h) / h^q))
      (𝓝[>] 0) (𝓝 ((b : ℝ)/c)) := tendsto_const_nhds.div ht hc.ne'
  have hn := he (Ioo_mem_nhds hb'.1 hb'.2)
  obtain ⟨u,hu,hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  obtain ⟨J,hJ⟩ := exists_pow_lt_of_lt_one (show 0 < u from hu)
    (inv_lt_one_of_one_lt₀ hr)
  rw [inv_pow] at hJ
  refine ⟨J,b,hb,?_⟩
  intro h hh hh'
  have hb'' : (b : ℝ) / (E m (1-h) / h^q) ∈ Ioo r⁻¹ r :=
    hu' ⟨hh,hh'.trans_lt hJ⟩
  rw [div_div_eq_mul_div] at hb''
  exact ⟨hb''.1.le,hb''.2.le⟩

theorem rational_samples (m : ℕ) (q : ℝ) (hr : 1 < r) :
    ∃ b : ℕ → ℚ, (∀ j, 0 < b j) ∧ ∀ j,
      (b j : ℝ)*node r j^q / E m (1-node r j) ∈ Icc r⁻¹ r := by
  have hx (j : ℕ) := rational_sample hr
    (div_pos (error_pos m (node_pos hr j) (node_le hr j))
      (Real.rpow_pos_of_pos (node_pos hr j) q))
  choose b hb hs using hx
  refine ⟨b,hb,?_⟩
  intro j
  have ht := hs j
  rw [div_div_eq_mul_div] at ht
  exact ⟨ht.1.le,ht.2.le⟩

/-- For fixed budget, any relative tolerance is attained by a single
positive quotient with rational table entries and an endpoint power. -/
theorem table (m : ℕ) {q c T : ℝ} (hq : 1 ≤ q) (hQ : q ≤ (2:ℝ)^m)
    (hc : 0 < c) (ht : Tendsto (fun h : ℝ => E m (1-h) / h^q) (𝓝[>] 0) (𝓝 c))
    (hT : 1 < T) :
    ∃ (r : ℚ) (D J : ℕ) (b : ℕ → ℚ), 1 < r ∧ 0 < D ∧ (∀ j, 0 < b j) ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        smooth r h q D J (fun j => b j) / E m (1-h) ∈ Icc T⁻¹ T := by
  obtain ⟨r,hr,hK⟩ := rational_mesh m hT
  have hr' : 1 < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨D,hD,hR₁,hR₂⟩ := smoothing_power m hr'
  obtain ⟨J,u,hu,hend⟩ := rational_tail m hr' hc ht
  obtain ⟨v,hv,hv'⟩ := rational_samples m q hr'
  let b := fun j => if j = J then u else v j
  have hb (j : ℕ) : 0 < b j := by
    unfold b
    split
    · exact hu
    · exact hv j
  have hs (j : ℕ) (_ : j ≤ J) :
      (b j : ℝ) * node r j^q / E m (1-node r j) ∈ Icc (r : ℝ)⁻¹ (r : ℝ) := by
    unfold b
    split
    next e => subst j; exact hend _ (node_pos hr' _) le_rfl
    next => exact hv' j
  have hbJ : b J = u := by simp [b]
  refine ⟨r,D,J,b,hr,hD,hb,?_⟩
  intro h hh hh'
  have ht' := smooth_bound m D J (b := fun j => (b j : ℝ)) hD hr' hh hh' hq hQ
    hr'.le (sub_pos.mpr hr') hR₁ hR₂ hs (by rw [hbJ]; exact hend)
  have hp : 0 < (r : ℝ) := by linarith
  have hf : 0 < factor m r := zero_lt_one.trans_le (factor_le m hr')
  have hu' : 0 < (r : ℝ)-1 := by linarith
  exact ⟨((inv_le_inv₀ (by linarith : 0 < T) (by positivity)).mpr hK.le).trans ht'.1,
    ht'.2.trans hK.le⟩

end SignBudget.Bell
