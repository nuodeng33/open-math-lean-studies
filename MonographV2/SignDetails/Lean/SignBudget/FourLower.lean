module

public import SignBudget.Jets
public import SignBudget.Separation

@[expose] public section

set_option autoImplicit false

open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget

namespace Four

open Jets

theorem endpoint (b : Bool) :
    (X-C (point b))^8 ∣ hermite - C (-2048 * point b) := by
  cases b
  · refine ⟨429*X^7 - 3432*X^6 + 11979*X^5 - 23760*X^4 + 29115*X^3 -
      22248*X^2 + 9949*X - 2048, ?_⟩
    simp [point,hermite,map_ofNat]
    ring
  · refine ⟨429*X^7 + 3432*X^6 + 11979*X^5 + 23760*X^4 + 29115*X^3 +
      22248*X^2 + 9949*X + 2048, ?_⟩
    simp [point,hermite,map_ofNat]
    ring

theorem endpoint_Z (b : Bool) : (X-C (point b))^8 ∣ Z := by
  rw [Z_eq, show ((X:Poly)^2 - 1) = (X-C (1:ℝ))*(X-C (-1:ℝ)) by simp; ring, mul_pow]
  cases b
  · exact dvd_mul_left _ _
  · exact dvd_mul_right _ _

theorem shift_cut (p : Poly) (b : Bool) (j : ℕ) (hj : j < 8) :
    (taylor (point b) (cut (C (-2048)*p) - hermite)).coeff j =
      -2048 * (taylor (point b) (p-C (point b))).coeff j := by
  have h := taylor_zero_low (endpoint b) hj
  have k := taylor_zero_low
    (dvd_mul_of_dvd_right (endpoint_Z b) (C ((C (-2048)*p).coeff 16))) hj
  rw [map_sub,coeff_sub, map_mul,taylor_mul,taylor_C,coeff_C_mul] at h
  rw [map_sub, coeff_sub, cut, map_sub, coeff_sub, k, sub_zero, taylor_mul,
    taylor_C,coeff_C_mul,map_sub,coeff_sub]
  linarith

/-- A sequence of programs with error o((1-δ)^7) would force the
cut polynomials to converge in all coefficients. -/
theorem forced_limit (p : ℕ → Poly) (δ ε b : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (h1 : ∀ n, δ n < 1)
    (hp : ∀ n, Feasible 4 (p n)) (hfit : ∀ n, Fits (p n) (δ n) (ε n))
    (herr : ∀ n, ε n ≤ b n*(1-δ n)^7)
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n j => (cut (C (-2048) * p n)).coeff j)
      atTop (𝓝 (fun j => hermite.coeff j)) := by
  let P (n : ℕ) := cut (C (-2048)*p n) - hermite
  have dP (n : ℕ) : (P n).natDegree ≤ 15 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (cut_deg _ ((natDegree_C_mul_le _ _).trans (hp n).bound)) hermite_deg
  have limb (w : Bool) (j : ℕ) (hj : j < 8) :
      Tendsto (fun n => (taylor (point w) (P n)).coeff j) atTop (𝓝 0) := by
    have hl := moving_ends le_rfl p δ ε b hδ h1 hp hfit herr hb w j (by omega)
    simp only [P,shift_cut _ w j hj]
    simpa using hl.const_mul (-2048)
  apply tendsto_pi_nhds.mpr
  intro j
  have q := two_points (r := 8) (by norm_num : 15 < 2*8) P dP limb j
  have s := q.add_const (hermite.coeff j)
  simpa only [P,coeff_sub,sub_add_cancel,zero_add] using s

theorem lower : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
    c*(1-δ)^7 ≤ E 4 δ := by
  by_contra! hn
  let b (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have hs (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ ε, ∃ p : Poly,
      Feasible 4 p ∧ Fits p δ ε ∧ ε ≤ b n*(1-δ)^7 := by
    obtain ⟨δ,hδ,h1,h⟩ := hn (b n) (by unfold b; positivity)
    obtain ⟨ε,⟨p,hp,he⟩,hl⟩ := exists_lt_of_csInf_lt (errors_nonempty 4 δ) h
    exact ⟨δ,hδ,h1,ε,p,hp,he,hl.le⟩
  choose δ hδ h1 ε p hp he hl using hs
  have hh := forced_limit p δ ε b hδ h1 hp he hl tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨U,hU,no⟩ := separated
  have hhU : ∀ᶠ n in atTop, (fun j => (cut (C (-2048)*p n)).coeff j) ∈ U := hh hU
  obtain ⟨n,hn⟩ := hhU.exists
  obtain ⟨S,hS,hm⟩ := hp n
  exact no _ ⟨S,hS,scale (-2048) hm⟩ hn

end Four
end SignBudget
