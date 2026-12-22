module

public import SignBudget.RemainderSeven

@[expose] public section

set_option autoImplicit false
open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Four
open Jets

/-- Linear observations on polynomials of fixed bounded degree preserve
coefficient convergence. The limiting observations need not be identified. -/
private theorem shift7_limit {P : ℕ → Poly}
    (hp : ∀ n, (P n).natDegree ≤ 16)
    (hc : ∀ i, ∃ l : ℝ, Tendsto (fun n => (P n).coeff i) atTop (𝓝 l))
    (a : ℝ) (j : ℕ) :
    ∃ l : ℝ, Tendsto (fun n => (taylor a (P n)).coeff j) atTop (𝓝 l) := by
  choose l hl using hc
  let d (i : ℕ) := (((X:Poly)+C a)^i).coeff j
  have h := tendsto_finsetSum (Finset.range 17) (fun i _ => (hl i).mul_const (d i))
  refine ⟨_,h.congr fun n => ?_⟩
  conv_rhs => rw [(P n).as_sum_range' 17 (by have := hp n; omega)]
  simp only [map_sum,finsetSum_coeff,taylor_monomial,coeff_C_mul,d]

/-- Once the sixteenth coefficient is bounded, the scaled endpoint
polynomials have limiting degree at most seven. -/
theorem profile7_degree_drop (h : ℕ → ℝ) (P : ℕ → Poly) (Q : Bool → Poly)
    (hh : ∀ n, 0 < h n) (hz : Tendsto h atTop (𝓝 0))
    (hp : ∀ n, Feasible 4 (P n))
    (hQ : ∀ w j, Tendsto (fun n => (profile7 (P n) w (h n)).coeff j)
      atTop (𝓝 ((Q w).coeff j)))
    (hb : ∃ K : ℝ, ∀ n, |(C (2048/429)*P n).coeff 16| ≤ K) :
    ∀ w, (Q w).natDegree ≤ 7 := by
  let A (n : ℕ) := (C (2048/429)*P n).coeff 16
  obtain ⟨K,hK⟩ := hb
  have hA (n : ℕ) : A n ∈ Icc (-K) K := abs_le.mp (hK n)
  obtain ⟨a,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq hA
  have ht := hφ.tendsto_atTop
  have hcut := rem7_limit h P Q hh hz hp hQ
  have hcoeff (i : ℕ) : ∃ l : ℝ, Tendsto (fun n => (P (φ n)).coeff i) atTop (𝓝 l) := by
    have h₁ := ((tendsto_pi_nhds.mp hcut i).comp ht).add (ha.mul_const (Z.coeff i))
    refine ⟨_,(h₁.const_mul (429/2048)).congr (fun n => ?_)⟩
    simp only [Function.comp_apply,cut,coeff_sub,A,coeff_C_mul]
    ring
  intro w
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hd (n : ℕ) : (P (φ n) - C (point w)).natDegree ≤ 16 :=
    (natDegree_sub_le _ _).trans (max_le (hp _).bound (by simp))
  have hcl (i : ℕ) : ∃ l : ℝ, Tendsto
      (fun n => (P (φ n) - C (point w)).coeff i) atTop (𝓝 l) := by
    obtain ⟨l,hl⟩ := hcoeff i
    exact ⟨_,by simpa only [coeff_sub] using hl.sub_const ((C (point w)).coeff i)⟩
  obtain ⟨l,hl⟩ := shift7_limit hd hcl (point w) j
  have hzero := hl.mul (((direction7_zero w hz).comp ht).pow (j-7))
  rw [zero_pow (by omega : j-7 ≠ 0),mul_zero] at hzero
  apply tendsto_nhds_unique ((hQ w j).comp ht)
  exact hzero.congr fun n => (profile7_coeff_high _ _ (hh _) _ hj.le).symm

end SignBudget.Four
