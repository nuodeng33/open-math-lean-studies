module

public import DropUnion.PrefixAndExclusion

/-! DROP-FLAG §4; DROP-B §§2–3; DROP-UNION §§2 & 4:
1. `D₀ = 0` divisor cubic recovery (`M_B` split, `π(K₀²)`, exact cubic in `ρ` with linear `-J_{K₀} W₀`
   and zero `W₀` in `ρ⁰, ρ², ρ³`, plane-cubic divided-difference & derivative recovery, and `|ρ| → ∞`
   proportionality exclusion).
2. Smooth orientation-reversing B-seam (`L_*` existence/uniqueness, `(τ, v) ↦ (1/τ, τ v)` partial
   derivatives and `4 × 4` Jacobian determinant `-τ`, seam congruence mod `V`, and `u`-kernel
   impossibility `(H + L_*) m - v ∉ V`).
3. C-edge & A-edge square formulas (`k² A + 2k(j B₀ + l C₁ + m₁ C₂) + (0, 0, 2 l m₁)`,
   `det [A, C₁, C₂] = -D₀`), projective escape classifications (`N² ∈ V` and `N² ∈ U_A`),
   complementary `X`/`S` multiplication injectivity, half-space boundary charts `2 X K + τ K²`,
   and C-branch `(w, u)` shift recovery. -/
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Metric Polynomial
noncomputable section

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro ⟨v, hv⟩; interval_cases v
  · exact h0
  · exact h1
  · exact h2

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro ⟨v, hv⟩; interval_cases v
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma fin6_cases {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i := by
  intro ⟨v, hv⟩; interval_cases v
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma vb0_eq (p : PrefixParams) : vBasis p 0 = 1 := rfl
private lemma vb1_eq (p : PrefixParams) : vBasis p 1 = X := rfl
private lemma vb2_eq (p : PrefixParams) : vBasis p 2 = S_poly := rfl
private lemma vb3_eq (p : PrefixParams) : vBasis p 3 = Q_poly := rfl
private lemma vb4_eq (p : PrefixParams) : vBasis p 4 = H_drop p := rfl
private lemma vb5_eq (p : PrefixParams) : vBasis p 5 = T_drop p := rfl

/-- Pure residual polynomial `v₀ X⁶ + v₁ X⁵ + v₂ X³` representing `v ∈ ℝ³ ≅ ⟨X⁶, X⁵, X³⟩`. -/
def polyOf3 (v : Fin 3 → ℝ) : ℝ[X] :=
  C (v 0) * X ^ 6 + C (v 1) * X ^ 5 + C (v 2) * X ^ 3

lemma hasCap_polyOf3 (v : Fin 3 → ℝ) : HasCap 6 (polyOf3 v) := by
  unfold polyOf3
  exact hasCap_add
    (hasCap_add (hasCap_C_mul _ (hasCap_X_pow 6))
      (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 5))))
    (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 3)))

lemma pi8653_polyOf3 (p : PrefixParams) (v : Fin 3 → ℝ) :
    pi8653 p (polyOf3 v) = v := by
  ext i; revert i; refine fin3_cases ?_ ?_ ?_ <;> (
    rw [pi8653_apply]
    unfold polyOf3 H_drop
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num)

/-- Any polynomial `P` of degree `≤ 8` with `P.coeff 7 = 0` differs from `polyOf3 (pi8653 p P)`
by a member of `V_sub p`. -/
lemma sub_polyOf3_pi8653_mem_V (p : PrefixParams) {P : ℝ[X]}
    (hcap : HasCap 8 P) (h7 : P.coeff 7 = 0) :
    P - polyOf3 (pi8653 p P) ∈ V_sub p := by
  obtain ⟨c8, c4, c2, c1, c0, hP⟩ := decomp_deg8_no7 p hcap h7
  have hdiff : P - polyOf3 (pi8653 p P) =
      c8 • vBasis p 4 + c4 • vBasis p 3 + c2 • vBasis p 2 +
      c1 • vBasis p 1 + c0 • vBasis p 0 := by
    nth_rw 1 [hP]
    rw [vb4_eq, vb3_eq, vb2_eq, vb1_eq, vb0_eq]
    unfold polyOf3
    simp only [poly_smul, mul_one]
    ring
  rw [hdiff]
  have hb : ∀ k : Fin 6, vBasis p k ∈ V_sub p := fun k => Submodule.subset_span ⟨k, rfl⟩
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (hb 4)) (Submodule.smul_mem _ _ (hb 3)))
    (Submodule.smul_mem _ _ (hb 2))) (Submodule.smul_mem _ _ (hb 1)))
    (Submodule.smul_mem _ _ (hb 0))

/-- Explicit coordinate decomposition and vanishing properties of `V_sub p`. -/
lemma mem_V_sub_props (p : PrefixParams) {P : ℝ[X]} (hP : P ∈ V_sub p) :
    HasCap 12 P ∧ P.coeff 11 = 0 ∧
    (P.coeff 12 = 0 → P.coeff 10 = 0 ∧ P.coeff 9 = 0 ∧ P.coeff 7 = 0 ∧ pi8653 p P = 0) := by
  have hgen : ∀ R ∈ V_sub p, ∃ (cT cH cQ cS cX c0 : ℝ),
      R = C cT * T_drop p + C cH * H_drop p + C cQ * Q_poly + C cS * S_poly + C cX * X + C c0 := by
    intro R hR
    unfold V_sub at hR
    induction hR using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      revert i
      refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_
      · exact ⟨0, 0, 0, 0, 0, 1, by rw [vb0_eq]; simp⟩
      · exact ⟨0, 0, 0, 0, 1, 0, by rw [vb1_eq]; simp⟩
      · exact ⟨0, 0, 0, 1, 0, 0, by rw [vb2_eq]; simp⟩
      · exact ⟨0, 0, 1, 0, 0, 0, by rw [vb3_eq]; simp⟩
      · exact ⟨0, 1, 0, 0, 0, 0, by rw [vb4_eq]; simp⟩
      · exact ⟨1, 0, 0, 0, 0, 0, by rw [vb5_eq]; simp⟩
    | zero => exact ⟨0, 0, 0, 0, 0, 0, by simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨t1, h1, q1, s1, x1, u1, rfl⟩
      rcases ihy with ⟨t2, h2, q2, s2, x2, u2, rfl⟩
      refine ⟨t1 + t2, h1 + h2, q1 + q2, s1 + s2, x1 + x2, u1 + u2, ?_⟩
      simp only [map_add]; ring
    | smul a x _ ihx =>
      rcases ihx with ⟨t1, h1, q1, s1, x1, u1, rfl⟩
      refine ⟨a * t1, a * h1, a * q1, a * s1, a * x1, a * u1, ?_⟩
      rw [poly_smul]; simp only [map_mul]; ring
  obtain ⟨cT, cH, cQ, cS, cX, c0, rfl⟩ := hgen P hP
  have hcap : HasCap 12 (C cT * T_drop p + C cH * H_drop p + C cQ * Q_poly + C cS * S_poly + C cX * X + C c0) :=
    hasCap_add
      (hasCap_add
        (hasCap_add
          (hasCap_add
            (hasCap_add (hasCap_C_mul _ (hasCap_T p))
              (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
            (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_Q)))
          (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_S)))
        (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_X)))
      (hasCap_mono (by decide) (hasCap_C _))
  have h11 : (C cT * T_drop p + C cH * H_drop p + C cQ * Q_poly + C cS * S_poly + C cX * X + C c0).coeff 11 = 0 := by
    unfold T_drop H_drop Q_poly S_poly
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  refine ⟨hcap, h11, fun h12 => ?_⟩
  have hcT : cT = 0 := by
    have h12' := h12
    unfold T_drop H_drop Q_poly S_poly at h12'
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h12'
    norm_num at h12'
    exact h12'
  subst hcT
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold H_drop Q_poly S_poly
    simp only [map_zero, zero_mul, zero_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  · unfold H_drop Q_poly S_poly
    simp only [map_zero, zero_mul, zero_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  · unfold H_drop Q_poly S_poly
    simp only [map_zero, zero_mul, zero_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  · ext i; revert i; refine fin3_cases ?_ ?_ ?_ <;> (
      rw [pi8653_apply, Pi.zero_apply]
      unfold H_drop Q_poly S_poly
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_zero, zero_mul, zero_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num)

/-! ### Part I: `D₀ = 0` Divisor Cubic Recovery & Boundedness (`DROP-B` §2 & `DROP-UNION` §4) -/

/-- `DROP-B` §2 line 135: decomposition of `M_B` in `L' = L + ρ K₀` and `W' = ψ + ρ L`. -/
theorem M_B_divisor_split (p : PrefixParams) (ρ : ℝ) (ψ L : ℝ[X]) :
    let L' := L + C ρ * K0_drop p
    let W' := ψ + C ρ * L
    M_B_poly p ρ ψ L =
      T_drop p * H_drop p + T_drop p * L' +
      C ρ * (H_drop p ^ 2 - T_drop p * K0_drop p) +
      H_drop p * W' + ψ * L := by
  intro L' W'
  dsimp only [L', W']
  unfold M_B_poly
  ring

/-- `DROP-B` §2 lines 150–157 & 176:
`π(K₀²) = (h - 2 δ, B - 2 ε, 2 (h - δ)(B - ε) - χ)`. -/
theorem pi8653_K0_sq (p : PrefixParams) :
    pi8653 p (K0_drop p ^ 2) =
      ![p.h - 2 * p.delta, p.B - 2 * p.eps,
        2 * (p.h - p.delta) * (p.B - p.eps) - p.chi] := by
  have hK0_sq : K0_drop p ^ 2 =
      X ^ 8 + C (2 * (p.h - p.delta)) * X ^ 6 + C (2 * (p.B - p.eps)) * X ^ 5 +
      C ((p.h - p.delta) ^ 2) * X ^ 4 + C (2 * (p.h - p.delta) * (p.B - p.eps)) * X ^ 3 +
      C ((p.B - p.eps) ^ 2) * X ^ 2 := by
    unfold K0_drop Q_poly S_poly
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [hK0_sq]
  ext i; revert i; refine fin3_cases ?_ ?_ ?_
  · rw [pi8653_apply]; unfold H_drop
    simp only [Matrix.cons_val_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num; ring
  · rw [pi8653_apply]; unfold H_drop
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num; ring
  · rw [pi8653_apply]; unfold H_drop
    simp only [Matrix.cons_val, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num

/-- Fixed `W₁ ∈ ⟨S, X⟩` cancelling rows `10` and `9` of `H² - T K₀ - δ² T` (`DROP-B` §2 lines 141–145). -/
def W1_drop (p : PrefixParams) : ℝ[X] :=
  C (-p.B ^ 2 + 2*p.B*p.f + p.d0 ^ 3 - 2*p.d0 ^ 2*p.h + p.d0*p.h ^ 2 - p.f ^ 2 + p.t6) * S_poly + C (-p.B*p.d0 ^ 2 + 4*p.B*p.d0*p.h - 4*p.B*p.h ^ 2 - p.chi*p.d0 + p.d0 ^ 2*p.f - 3*p.d0*p.f*p.h + 3*p.f*p.h ^ 2 + p.t5) * X

def divisorQ2 (p : PrefixParams) (lpQ lpS lpX : ℝ) : Fin 3 → ℝ :=
  ![p.B ^ 2 - 2*p.B*p.f - p.d0 ^ 3 + 2*p.d0 ^ 2*p.h - p.d0*p.h ^ 2 - 2*p.d0*lpQ + p.f ^ 2 + 2*p.h*lpQ + 2*lpS - p.t6, p.B*p.d0 ^ 2 - 4*p.B*p.d0*p.h + 4*p.B*p.h ^ 2 + 2*p.B*lpQ + p.chi*p.d0 - p.d0 ^ 2*p.f + 3*p.d0*p.f*p.h - 3*p.f*p.h ^ 2 - 2*p.f*lpQ + 2*lpX - p.t5, 2*p.B ^ 3 - 5*p.B ^ 2*p.f - 3*p.B*p.d0 ^ 3 + 10*p.B*p.d0 ^ 2*p.h - 14*p.B*p.d0*p.h ^ 2 + 4*p.B*p.f ^ 2 + 8*p.B*p.h ^ 3 + 4*p.B*lpS - 2*p.B*p.t6 - p.chi*p.d0 ^ 2 + 2*p.chi*p.d0*p.h - 2*p.chi*lpQ + 2*p.d0 ^ 3*p.f - 7*p.d0 ^ 2*p.f*p.h + 10*p.d0*p.f*p.h ^ 2 - 2*p.d0*lpX + p.d0*p.t5 - p.f ^ 3 - 6*p.f*p.h ^ 3 - 2*p.f*lpS + p.f*p.t6 + 4*p.h*lpX - 2*p.h*p.t5]

def divisorQ1Base (p : PrefixParams) (lpQ lpS lpX : ℝ) : Fin 3 → ℝ :=
  ![-p.B ^ 2*p.d0 ^ 2 + 6*p.B ^ 2*p.d0*p.h - 7*p.B ^ 2*p.h ^ 2 - p.B ^ 2*lpQ - p.B*p.chi*p.d0 + p.B*p.d0 ^ 2*p.f - 4*p.B*p.d0*p.f*p.h + 5*p.B*p.f*p.h ^ 2 + 2*p.B*p.f*lpQ - p.B*p.t5 + p.chi ^ 2 - p.chi*p.f*p.h - p.d0 ^ 3*p.h ^ 2 + p.d0 ^ 3*lpQ + 2*p.d0 ^ 2*p.h ^ 3 - 2*p.d0 ^ 2*p.h*lpQ - p.d0 ^ 2*p.t6 - p.d0*p.h ^ 4 + p.d0*p.h ^ 2*lpQ + p.d0*p.h*p.t6 - p.f ^ 2*lpQ + p.f*p.t5 + p.h*lpQ ^ 2 - 2*lpQ*lpS + lpQ*p.t6, 2*p.B ^ 3*p.d0 - 3*p.B ^ 3*p.h - p.B ^ 2*p.chi - p.B ^ 2*p.d0*p.f + 2*p.B ^ 2*p.f*p.h + p.B*p.chi*p.f - p.B*p.d0 ^ 3*p.h + 2*p.B*p.d0 ^ 2*p.h ^ 2 - p.B*p.d0 ^ 2*lpQ - p.B*p.d0*p.h ^ 3 + 4*p.B*p.d0*p.h*lpQ - p.B*p.d0*p.t6 - 4*p.B*p.h ^ 2*lpQ + p.B*p.h*p.t6 + p.B*lpQ ^ 2 + p.chi*p.d0 ^ 3 - 2*p.chi*p.d0 ^ 2*p.h + p.chi*p.d0*p.h ^ 2 - p.chi*p.d0*lpQ - p.chi*p.f ^ 2 + p.chi*p.t6 + p.d0 ^ 2*p.f*lpQ - p.d0 ^ 2*p.t5 - 3*p.d0*p.f*p.h*lpQ + 2*p.d0*p.h*p.t5 + p.d0*p.t3 + 3*p.f*p.h ^ 2*lpQ - p.h ^ 2*p.t5 - 2*p.h*p.t3 - 2*lpQ*lpX + lpQ*p.t5, 2*p.B ^ 2*p.chi*p.d0 - 3*p.B ^ 2*p.chi*p.h - p.B ^ 2*lpX - p.B*p.chi*p.d0*p.f + 2*p.B*p.chi*p.f*p.h - p.B*p.d0 ^ 2*lpS + 4*p.B*p.d0*p.h*lpS + 2*p.B*p.f*lpX - 4*p.B*p.h ^ 2*lpS - p.chi ^ 2*p.f - p.chi*p.d0 ^ 3*p.h + 2*p.chi*p.d0 ^ 2*p.h ^ 2 - p.chi*p.d0*p.h ^ 3 - p.chi*p.d0*lpS - p.chi*p.d0*p.t6 + p.chi*p.h*p.t6 + p.chi*lpQ ^ 2 + p.d0 ^ 3*lpX + p.d0 ^ 2*p.f*lpS - 2*p.d0 ^ 2*p.h*lpX - p.d0 ^ 2*p.t3 - 3*p.d0*p.f*p.h*lpS + p.d0*p.h ^ 2*lpX + 2*p.d0*p.h*p.t3 - p.f ^ 2*lpX + 3*p.f*p.h ^ 2*lpS - p.h ^ 2*p.t3 - 2*lpS*lpX + lpS*p.t5 + lpX*p.t6]

/-- `DROP-B` §2 lines 148–154 & `DROP-UNION` §4 line 169:
Exact polynomial reduction of `M_B` in `(ρ, c, W₀, L')` proving:
- after removing the high `V² / V` terms (including `W₀ L'`), degree is `≤ 11`, rows `10` and `9`
  vanish, and row `11` is `ρ D₀` (vanishing on the divisor `D₀ = 0`),
- the `pi8653` residual equals
  `c • K(L') + (c * ρ) • (0, 0, D₀) - ρ³ • π(K₀²) + ρ² • Q₂(L') + ρ • (Q₁(L') - J_{K₀} W₀)`,
  where `Q₂, Q₁` have zero dependence on `W₀ = (w0S, w0X)` and `c` (and the `ρ⁰` constant term vanishes
  identically once `W₀ L'` is removed). -/
theorem divisor_cubic_residual_identity (p : PrefixParams)
    (ρ c lpQ lpS lpX w0S w0X : ℝ) :
    let L' := eplusPoly lpQ lpS lpX
    let L := L' - C ρ * K0_drop p
    let W0 := C w0S * S_poly + C w0X * X
    let ψ := W0 + C ρ * (W1_drop p - L') + C (ρ ^ 2) * K0_drop p + C c * L0_drop p
    let M_red := M_B_poly p ρ ψ L -
      (T_drop p * H_drop p + T_drop p * L' +
        C (c + (p.d0 ^ 2*ρ - 2*p.d0*p.h*ρ + p.h ^ 2*ρ)) * T_drop p +
        H_drop p * (W0 + C ρ * W1_drop p) +
        C (p.B ^ 2*ρ - 2*p.B*p.f*ρ - p.d0 ^ 3*ρ + 2*p.d0 ^ 2*p.h*ρ - p.d0*p.h ^ 2*ρ + p.f ^ 2*ρ - ρ*p.t6) * (H_drop p * S_poly) +
        C (p.B*p.d0 ^ 2*ρ - 4*p.B*p.d0*p.h*ρ + 4*p.B*p.h ^ 2*ρ + p.chi*p.d0*ρ - p.d0 ^ 2*p.f*ρ + 3*p.d0*p.f*p.h*ρ - 3*p.f*p.h ^ 2*ρ - ρ*p.t5) * (H_drop p * X) + W0 * L')
    HasCap 11 M_red ∧
    M_red.coeff 11 = ρ * p.D0_drop ∧
    M_red.coeff 10 = 0 ∧
    M_red.coeff 9 = 0 ∧
    pi8653 p M_red =
      c • K_drop p L' + (c * ρ) • ![0, 0, p.D0_drop] -
      (ρ ^ 3) • pi8653 p (K0_drop p ^ 2) +
      (ρ ^ 2) • divisorQ2 p lpQ lpS lpX +
      ρ • (divisorQ1Base p lpQ lpS lpX -
        (J_mat p (p.h - p.delta) (p.B - p.eps)).mulVec ![0, w0S, w0X]) := by
  intro L' L W0 ψ M_red
  have hM_eq : M_red =
      C (ρ * p.D0_drop) * X ^ 11 +
      C (-2*p.B ^ 2*p.d0*ρ + 3*p.B ^ 2*p.h*ρ + p.B*p.d0*p.f*ρ - 2*p.B*p.f*p.h*ρ + c*p.d0*p.h - c*p.h ^ 2 + c*lpQ - c*ρ + p.chi*p.f*ρ + p.d0 ^ 3*p.h*ρ - 2*p.d0 ^ 2*p.h ^ 2*ρ + p.d0*p.h ^ 3*ρ + p.d0*ρ*p.t6 - p.h*ρ*p.t6 - lpQ ^ 2*ρ + 2*lpQ*ρ ^ 2 - ρ ^ 3) * X ^ 8 +
      C (-p.B ^ 3*ρ + 2*p.B ^ 2*p.f*ρ + p.B*p.d0 ^ 2*p.h*ρ - p.B*p.f ^ 2*ρ - 2*p.B*p.h ^ 3*ρ - p.B*ρ*p.t6 - p.chi*p.d0 ^ 2*ρ + p.chi*p.d0*p.h*ρ - p.chi*p.h ^ 2*ρ - p.d0*p.f*p.h ^ 2*ρ + p.d0*ρ*p.t5 + 2*p.f*p.h ^ 3*ρ + p.f*ρ*p.t6 - p.h*ρ*p.t5 - ρ*p.t3) * X ^ 7 +
      C (-p.B ^ 2*c - p.B ^ 2*p.d0 ^ 2*ρ + 4*p.B ^ 2*p.d0*p.h*ρ - 4*p.B ^ 2*p.h ^ 2*ρ - p.B ^ 2*lpQ*ρ + p.B ^ 2*ρ ^ 2 + p.B*c*p.f - p.B*p.chi*p.d0*ρ + p.B*p.d0 ^ 2*p.f*ρ - 3*p.B*p.d0*p.f*p.h*ρ + 3*p.B*p.f*p.h ^ 2*ρ + 2*p.B*p.f*lpQ*ρ - 2*p.B*p.f*ρ ^ 2 - p.B*ρ*p.t5 + c*p.d0*lpQ - c*p.h*lpQ - c*p.h*ρ + c*lpS - c*p.t6 + p.chi ^ 2*ρ + p.d0 ^ 3*lpQ*ρ - p.d0 ^ 3*ρ ^ 2 - 2*p.d0 ^ 2*p.h*lpQ*ρ + 2*p.d0 ^ 2*p.h*ρ ^ 2 - p.d0 ^ 2*ρ*p.t6 + p.d0*p.h ^ 2*lpQ*ρ - p.d0*p.h ^ 2*ρ ^ 2 + 2*p.d0*p.h*ρ*p.t6 - 2*p.d0*lpQ*ρ ^ 2 + 2*p.d0*ρ ^ 3 - p.f ^ 2*lpQ*ρ + p.f ^ 2*ρ ^ 2 + p.f*ρ*p.t5 - p.h ^ 2*ρ*p.t6 + 4*p.h*lpQ*ρ ^ 2 - 4*p.h*ρ ^ 3 - 2*lpQ*lpS*ρ + lpQ*ρ*p.t6 + 2*lpS*ρ ^ 2 - ρ ^ 2*p.t6 - ρ*w0S) * X ^ 6 +
      C (-p.B ^ 2*p.chi*ρ - p.B*c*lpQ - p.B*c*ρ + 2*p.B*p.chi*p.f*ρ - p.B*p.d0 ^ 2*lpQ*ρ + p.B*p.d0 ^ 2*ρ ^ 2 + 4*p.B*p.d0*p.h*lpQ*ρ - 4*p.B*p.d0*p.h*ρ ^ 2 - 4*p.B*p.h ^ 2*lpQ*ρ + 4*p.B*p.h ^ 2*ρ ^ 2 + 4*p.B*lpQ*ρ ^ 2 - 4*p.B*ρ ^ 3 + c*p.chi*p.d0 - c*p.chi*p.h + c*p.f*lpQ + c*lpX - c*p.t5 + p.chi*p.d0 ^ 3*ρ - 2*p.chi*p.d0 ^ 2*p.h*ρ + p.chi*p.d0*p.h ^ 2*ρ - p.chi*p.d0*lpQ*ρ + p.chi*p.d0*ρ ^ 2 - p.chi*p.f ^ 2*ρ + p.chi*ρ*p.t6 + p.d0 ^ 2*p.f*lpQ*ρ - p.d0 ^ 2*p.f*ρ ^ 2 - p.d0 ^ 2*ρ*p.t5 - 3*p.d0*p.f*p.h*lpQ*ρ + 3*p.d0*p.f*p.h*ρ ^ 2 + 2*p.d0*p.h*ρ*p.t5 + p.d0*ρ*p.t3 + 3*p.f*p.h ^ 2*lpQ*ρ - 3*p.f*p.h ^ 2*ρ ^ 2 - 2*p.f*lpQ*ρ ^ 2 + 2*p.f*ρ ^ 3 - p.h ^ 2*ρ*p.t5 - 2*p.h*ρ*p.t3 - 2*lpQ*lpX*ρ + lpQ*ρ*p.t5 + 2*lpX*ρ ^ 2 - ρ ^ 2*p.t5 - ρ*w0X) * X ^ 5 +
      C (-p.B ^ 2*p.d0*ρ ^ 2 + 2*p.B ^ 2*p.h*ρ ^ 2 - p.B ^ 2*lpS*ρ - p.B*c*p.chi - p.B*p.chi*p.d0 ^ 2*ρ + 4*p.B*p.chi*p.d0*p.h*ρ - 4*p.B*p.chi*p.h ^ 2*ρ + 2*p.B*p.d0*p.f*ρ ^ 2 - 4*p.B*p.f*p.h*ρ ^ 2 + 2*p.B*p.f*lpS*ρ - 2*p.B*ρ*p.t3 + c*p.chi*p.f + c*p.d0 ^ 2*ρ - 3*c*p.d0*p.h*ρ + c*p.d0*lpS + 2*c*p.h ^ 2*ρ - c*p.h*lpS - p.chi ^ 2*p.d0*ρ + p.chi*p.d0 ^ 2*p.f*ρ - 3*p.chi*p.d0*p.f*p.h*ρ + 3*p.chi*p.f*p.h ^ 2*ρ + p.chi*ρ*p.t5 + p.d0 ^ 4*ρ ^ 2 - 4*p.d0 ^ 3*p.h*ρ ^ 2 + p.d0 ^ 3*lpS*ρ + 5*p.d0 ^ 2*p.h ^ 2*ρ ^ 2 - 2*p.d0 ^ 2*p.h*lpS*ρ - p.d0 ^ 2*ρ ^ 3 - p.d0*p.f ^ 2*ρ ^ 2 - 2*p.d0*p.h ^ 3*ρ ^ 2 + p.d0*p.h ^ 2*lpS*ρ + 4*p.d0*p.h*ρ ^ 3 - 2*p.d0*lpS*ρ ^ 2 + p.d0*ρ ^ 2*p.t6 + p.d0*ρ*w0S + 2*p.f ^ 2*p.h*ρ ^ 2 - p.f ^ 2*lpS*ρ + p.f*ρ*p.t3 - 4*p.h ^ 2*ρ ^ 3 + 4*p.h*lpS*ρ ^ 2 - 2*p.h*ρ ^ 2*p.t6 - 2*p.h*ρ*w0S - lpS ^ 2*ρ + lpS*ρ*p.t6) * X ^ 4 +
      C (2*p.B ^ 3*ρ ^ 2 - 5*p.B ^ 2*p.f*ρ ^ 2 - p.B ^ 2*lpX*ρ - 3*p.B*c*p.d0*ρ + 4*p.B*c*p.h*ρ - p.B*c*lpS - 3*p.B*p.d0 ^ 3*ρ ^ 2 + 10*p.B*p.d0 ^ 2*p.h*ρ ^ 2 - p.B*p.d0 ^ 2*lpS*ρ - 14*p.B*p.d0*p.h ^ 2*ρ ^ 2 + 4*p.B*p.d0*p.h*lpS*ρ + 4*p.B*p.d0*ρ ^ 3 + 4*p.B*p.f ^ 2*ρ ^ 2 + 2*p.B*p.f*lpX*ρ + 8*p.B*p.h ^ 3*ρ ^ 2 - 4*p.B*p.h ^ 2*lpS*ρ - 8*p.B*p.h*ρ ^ 3 + 4*p.B*lpS*ρ ^ 2 - 2*p.B*ρ ^ 2*p.t6 - 2*p.B*ρ*w0S + 2*c*p.d0*p.f*ρ + c*p.d0*lpX - 3*c*p.f*p.h*ρ + c*p.f*lpS - c*p.h*lpX - c*p.t3 - p.chi*p.d0 ^ 2*ρ ^ 2 + 2*p.chi*p.d0*p.h*ρ ^ 2 - p.chi*p.d0*lpS*ρ + 2*p.d0 ^ 3*p.f*ρ ^ 2 + p.d0 ^ 3*lpX*ρ - 7*p.d0 ^ 2*p.f*p.h*ρ ^ 2 + p.d0 ^ 2*p.f*lpS*ρ - 2*p.d0 ^ 2*p.h*lpX*ρ - p.d0 ^ 2*ρ*p.t3 + 10*p.d0*p.f*p.h ^ 2*ρ ^ 2 - 3*p.d0*p.f*p.h*lpS*ρ - 2*p.d0*p.f*ρ ^ 3 + p.d0*p.h ^ 2*lpX*ρ + 2*p.d0*p.h*ρ*p.t3 - 2*p.d0*lpX*ρ ^ 2 + p.d0*ρ ^ 2*p.t5 + p.d0*ρ*w0X - p.f ^ 3*ρ ^ 2 - p.f ^ 2*lpX*ρ - 6*p.f*p.h ^ 3*ρ ^ 2 + 3*p.f*p.h ^ 2*lpS*ρ + 4*p.f*p.h*ρ ^ 3 - 2*p.f*lpS*ρ ^ 2 + p.f*ρ ^ 2*p.t6 + p.f*ρ*w0S - p.h ^ 2*ρ*p.t3 + 4*p.h*lpX*ρ ^ 2 - 2*p.h*ρ ^ 2*p.t5 - 2*p.h*ρ*w0X - 2*lpS*lpX*ρ + lpS*ρ*p.t5 + lpX*ρ*p.t6) * X ^ 3 +
      C (2*p.B ^ 2*c*ρ + 2*p.B ^ 2*p.d0 ^ 2*ρ ^ 2 - 8*p.B ^ 2*p.d0*p.h*ρ ^ 2 + 8*p.B ^ 2*p.h ^ 2*ρ ^ 2 - 4*p.B ^ 2*ρ ^ 3 - 3*p.B*c*p.f*ρ - p.B*c*lpX + 2*p.B*p.chi*p.d0*ρ ^ 2 - 3*p.B*p.d0 ^ 2*p.f*ρ ^ 2 - p.B*p.d0 ^ 2*lpX*ρ + 10*p.B*p.d0*p.f*p.h*ρ ^ 2 + 4*p.B*p.d0*p.h*lpX*ρ - 10*p.B*p.f*p.h ^ 2*ρ ^ 2 + 4*p.B*p.f*ρ ^ 3 - 4*p.B*p.h ^ 2*lpX*ρ + 4*p.B*lpX*ρ ^ 2 - 2*p.B*ρ ^ 2*p.t5 - 2*p.B*ρ*w0X + c*p.f ^ 2*ρ + c*p.f*lpX - p.chi*p.d0*p.f*ρ ^ 2 - p.chi*p.d0*lpX*ρ + p.d0 ^ 2*p.f ^ 2*ρ ^ 2 + p.d0 ^ 2*p.f*lpX*ρ - 3*p.d0*p.f ^ 2*p.h*ρ ^ 2 - 3*p.d0*p.f*p.h*lpX*ρ + 3*p.f ^ 2*p.h ^ 2*ρ ^ 2 - p.f ^ 2*ρ ^ 3 + 3*p.f*p.h ^ 2*lpX*ρ - 2*p.f*lpX*ρ ^ 2 + p.f*ρ ^ 2*p.t5 + p.f*ρ*w0X - lpX ^ 2*ρ + lpX*ρ*p.t5) * X ^ 2 := by
    dsimp only [M_red, ψ, W0, L, L']
    unfold M_B_poly W1_drop T_drop H_drop L0_drop K0_drop eplusPoly Q_poly S_poly
      PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.g PrefixParams.delta PrefixParams.eps
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    ring
  have hcap : HasCap 11 M_red := by
    rw [hM_eq]
    repeat (first
      | refine hasCap_add ?_ ?_
      | exact hasCap_C_mul _ (hasCap_X_pow 11)
      | exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow _)))
  have h11 : M_red.coeff 11 = ρ * p.D0_drop := by
    rw [hM_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num
  have h10 : M_red.coeff 10 = 0 := by
    rw [hM_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num
  have h9 : M_red.coeff 9 = 0 := by
    rw [hM_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num
  have hK_Lp : K_drop p L' =
      ![p.B * p.eps - p.d0 * p.h * p.h + p.h ^ 3 - p.h * lpQ + lpQ * p.delta + lpS - p.t6,
        -p.B * p.d0 * p.h + p.B * p.h ^ 2 - p.B * lpQ + p.chi * p.delta + lpQ * p.eps + lpX - p.t5,
        -p.chi * p.d0 * p.h + p.chi * p.h ^ 2 - p.chi * lpQ + lpS * p.eps + lpX * p.delta - p.t3] := by
    have hRLp : (H_drop p + L') * L0_drop p - T_drop p =
        C (p.h * p.delta + lpQ) * X ^ 8 +
        C (p.B * p.eps + lpQ * p.delta + lpS - p.t6) * X ^ 6 +
        C (p.chi * p.delta + lpQ * p.eps + lpX - p.t5) * X ^ 5 +
        C (p.chi * p.eps + lpS * p.delta) * X ^ 4 +
        C (lpS * p.eps + lpX * p.delta - p.t3) * X ^ 3 +
        C (lpX * p.eps) * X ^ 2 := by
      dsimp only [L']
      unfold H_drop T_drop L0_drop eplusPoly Q_poly S_poly
        PrefixParams.g PrefixParams.delta PrefixParams.eps
      simp only [map_add, map_sub, map_mul]
      ring
    unfold K_drop
    rw [hRLp]
    ext i; revert i; refine fin3_cases ?_ ?_ ?_ <;> (
      rw [pi8653_apply]
      unfold H_drop PrefixParams.delta
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      norm_num
      ring)
  refine ⟨hcap, h11, h10, h9, ?_⟩
  rw [hM_eq, pi8653_K0_sq, hK_Lp]
  ext i; revert i; refine fin3_cases ?_ ?_ ?_ <;> (
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      pi8653_apply, divisorQ2, divisorQ1Base, J_mat, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    unfold H_drop PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num
    ring)

/-- `DROP-B` §2 lines 158–166 (Plane-cubic divided-difference uniqueness). -/
theorem plane_cubic_divided_diff_fixes_u
    (a3 a2 a1 a0 u : Fin 2 → ℝ) {ρ1 ρ2 : ℝ} (hne : ρ1 ≠ ρ2)
    (heq : (ρ1 ^ 3) • a3 + (ρ1 ^ 2) • a2 + ρ1 • (a1 + u) + a0 =
           (ρ2 ^ 3) • a3 + (ρ2 ^ 2) • a2 + ρ2 • (a1 + u) + a0) :
    u = -((ρ1 ^ 2 + ρ1 * ρ2 + ρ2 ^ 2) • a3 + (ρ1 + ρ2) • a2 + a1) := by
  have hsub : ρ1 - ρ2 ≠ 0 := sub_ne_zero.mpr hne
  ext j
  have hj := congrFun heq j
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
  have hfac : (ρ1 - ρ2) * (u j + ((ρ1 ^ 2 + ρ1 * ρ2 + ρ2 ^ 2) * a3 j + (ρ1 + ρ2) * a2 j + a1 j)) = 0 := by
    linarith
  have hzero := (mul_eq_zero.mp hfac).resolve_left hsub
  linarith

/-- `DROP-B` §2 lines 164–166 (Plane-cubic immersive derivative condition). -/
theorem plane_cubic_deriv_zero_fixes_u
    (a3 a2 a1 u : Fin 2 → ℝ) (ρ : ℝ)
    (hderiv : (3 * ρ ^ 2) • a3 + (2 * ρ) • a2 + (a1 + u) = 0) :
    u = -((3 * ρ ^ 2) • a3 + (2 * ρ) • a2 + a1) := by
  ext j
  have hj := congrFun hderiv j
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
  linarith

/-- `DROP-B` §2 lines 168–178 (Asymptotic `|ρ_n| → ∞` proportionality exclusion). -/
theorem divisor_unbounded_rho_forces_proportional
    {ρ c : ℕ → ℝ} (hρ_ne : ∀ n, ρ n ≠ 0)
    {K : ℕ → Fin 3 → ℝ} {K_lim a3 : Fin 3 → ℝ}
    (hK_lim : Tendsto K atTop (𝓝 K_lim))
    (hK_pair : K_lim 0 ≠ 0 ∨ K_lim 1 ≠ 0)
    (hdiv : Tendsto (fun n => ((ρ n) ^ 3)⁻¹ • (c n • K n - ((ρ n) ^ 3) • a3)) atTop (𝓝 0)) :
    K_lim 0 * a3 1 = K_lim 1 * a3 0 := by
  have hcoord : ∀ j : Fin 3, Tendsto (fun n => (c n / (ρ n) ^ 3) * K n j) atTop (𝓝 (a3 j)) := by
    intro j
    have hj := (tendsto_pi_nhds.mp hdiv) j
    have heq : (fun n => ((ρ n) ^ 3)⁻¹ * (c n * K n j - (ρ n) ^ 3 * a3 j)) =
        (fun n => (c n / (ρ n) ^ 3) * K n j - a3 j) := by
      funext n
      have h3 : (ρ n) ^ 3 ≠ 0 := pow_ne_zero 3 (hρ_ne n)
      calc ((ρ n) ^ 3)⁻¹ * (c n * K n j - (ρ n) ^ 3 * a3 j)
          = (c n / (ρ n) ^ 3) * K n j - (((ρ n) ^ 3)⁻¹ * (ρ n) ^ 3) * a3 j := by
              rw [div_eq_mul_inv]; ring
        _ = (c n / (ρ n) ^ 3) * K n j - a3 j := by
              rw [inv_mul_cancel₀ h3, one_mul]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hj
    rw [heq] at hj
    simpa using hj.add (tendsto_const_nhds (x := a3 j))
  have h0 := hcoord 0
  have h1 := hcoord 1
  have hK0 := (tendsto_pi_nhds.mp hK_lim) 0
  have hK1 := (tendsto_pi_nhds.mp hK_lim) 1
  rcases hK_pair with hk0 | hk1
  · have hq : Tendsto (fun n => ((c n / (ρ n) ^ 3) * K n 0) / K n 0) atTop (𝓝 (a3 0 / K_lim 0)) :=
      h0.div hK0 hk0
    have hmul1 : Tendsto (fun n => (((c n / (ρ n) ^ 3) * K n 0) / K n 0) * K n 1) atTop
        (𝓝 ((a3 0 / K_lim 0) * K_lim 1)) := hq.mul hK1
    have hK0_ev : ∀ᶠ n in atTop, K n 0 ≠ 0 := hK0.eventually_ne hk0
    have hcongr : (fun n => (((c n / (ρ n) ^ 3) * K n 0) / K n 0) * K n 1) =ᶠ[atTop]
        (fun n => (c n / (ρ n) ^ 3) * K n 1) := by
      filter_upwards [hK0_ev] with n hn
      field_simp [hn]
    have hlim_eq := tendsto_nhds_unique (hmul1.congr' hcongr) h1
    field_simp [hk0] at hlim_eq
    linarith
  · have hq : Tendsto (fun n => ((c n / (ρ n) ^ 3) * K n 1) / K n 1) atTop (𝓝 (a3 1 / K_lim 1)) :=
      h1.div hK1 hk1
    have hmul0 : Tendsto (fun n => (((c n / (ρ n) ^ 3) * K n 1) / K n 1) * K n 0) atTop
        (𝓝 ((a3 1 / K_lim 1) * K_lim 0)) := hq.mul hK0
    have hK1_ev : ∀ᶠ n in atTop, K n 1 ≠ 0 := hK1.eventually_ne hk1
    have hcongr : (fun n => (((c n / (ρ n) ^ 3) * K n 1) / K n 1) * K n 0) =ᶠ[atTop]
        (fun n => (c n / (ρ n) ^ 3) * K n 0) := by
      filter_upwards [hK1_ev] with n hn
      field_simp [hn]
    have hlim_eq := tendsto_nhds_unique (hmul0.congr' hcongr) h0
    field_simp [hk1] at hlim_eq
    linarith

/-! ### Part II: Smooth Orientation-Reversing B-Seam (`DROP-B` §3 & `DROP-UNION` §4) -/

/-- Explicit coordinates `(lQ_*, lS_*, lX_*)` of the unique zero `L_* ∈ E_+` of `K_drop` when `D₀ ≠ 0`. -/
def L_star_coords (p : PrefixParams) : Fin 3 → ℝ :=
  ![(-p.B ^ 3 + 2*p.B ^ 2*p.f + p.B*p.d0 ^ 2*p.h - 3*p.B*p.d0*p.h ^ 2 - p.B*p.f ^ 2 + 2*p.B*p.h ^ 3 - p.B*p.t6 - p.chi*p.d0 ^ 2 + p.chi*p.d0*p.h + p.d0*p.f*p.h ^ 2 + p.d0*p.t5 - p.f*p.h ^ 3 + p.f*p.t6 - p.h*p.t5 - p.t3) / p.D0_drop,
    (-2*p.B ^ 3*p.d0 + 2*p.B ^ 3*p.h + p.B ^ 2*p.chi + 3*p.B ^ 2*p.d0*p.f - 3*p.B ^ 2*p.f*p.h - p.B*p.chi*p.f - p.B*p.d0 ^ 3*p.h + 2*p.B*p.d0 ^ 2*p.h ^ 2 - p.B*p.d0*p.f ^ 2 - p.B*p.d0*p.h ^ 3 - 2*p.B*p.d0*p.t6 + p.B*p.f ^ 2*p.h + 2*p.B*p.h*p.t6 + p.chi*p.d0 ^ 3 - 3*p.chi*p.d0 ^ 2*p.h + 3*p.chi*p.d0*p.h ^ 2 - p.chi*p.h ^ 3 + p.chi*p.t6 + p.d0 ^ 2*p.f*p.h ^ 2 - p.d0 ^ 2*p.t5 - 2*p.d0*p.f*p.h ^ 3 + p.d0*p.f*p.t6 + 3*p.d0*p.h*p.t5 + p.d0*p.t3 + p.f*p.h ^ 4 - p.f*p.h*p.t6 - 2*p.h ^ 2*p.t5 - 2*p.h*p.t3) / p.D0_drop,
    (-2*p.B ^ 4 + 5*p.B ^ 3*p.f - p.B ^ 2*p.d0 ^ 2*p.h + p.B ^ 2*p.d0*p.h ^ 2 - 4*p.B ^ 2*p.f ^ 2 - 2*p.B ^ 2*p.t6 + p.B*p.chi*p.d0 ^ 2 - 4*p.B*p.chi*p.d0*p.h + 3*p.B*p.chi*p.h ^ 2 + p.B*p.d0 ^ 2*p.f*p.h - p.B*p.d0*p.t5 + p.B*p.f ^ 3 - p.B*p.f*p.h ^ 3 + 3*p.B*p.f*p.t6 + 2*p.B*p.h*p.t5 - 2*p.B*p.t3 - p.chi ^ 2*p.d0 + p.chi ^ 2*p.h - p.chi*p.d0 ^ 2*p.f + 4*p.chi*p.d0*p.f*p.h - 3*p.chi*p.f*p.h ^ 2 + p.chi*p.t5 - p.d0*p.f ^ 2*p.h ^ 2 + p.d0*p.f*p.t5 + p.f ^ 2*p.h ^ 3 - p.f ^ 2*p.t6 - 2*p.f*p.h*p.t5 + p.f*p.t3) / p.D0_drop]

/-- `DROP-B` §3 lines 196–198: when `D₀ ≠ 0`, `L ↦ K(L)` has a unique zero `L_* ∈ E_+`. -/
theorem L_star_exists_unique (p : PrefixParams) (hD0 : p.D0_drop ≠ 0) :
    let c := L_star_coords p
    K_drop p (eplusPoly (c 0) (c 1) (c 2)) = 0 ∧
    ∀ lQ lS lX : ℝ, K_drop p (eplusPoly lQ lS lX) = 0 →
      lQ = c 0 ∧ lS = c 1 ∧ lX = c 2 := by
  intro c
  have hK_aff : ∀ lQ lS lX : ℝ,
      K_drop p (eplusPoly lQ lS lX) =
        pi8653 p (H_drop p * L0_drop p - T_drop p) +
        (J_mat p p.delta p.eps).mulVec ![lQ, lS, lX] := by
    intro lQ lS lX
    have hsplit : (H_drop p + eplusPoly lQ lS lX) * L0_drop p - T_drop p =
        (H_drop p * L0_drop p - T_drop p) + monicQuartic p.delta p.eps * eplusPoly lQ lS lX := by
      unfold L0_drop monicQuartic; ring
    unfold K_drop
    rw [hsplit, map_add, pi8653_mul_eplus]
  have hB0 : pi8653 p (H_drop p * L0_drop p - T_drop p) =
      ![p.B * p.eps - p.d0 * p.h ^ 2 + p.h ^ 3 - p.t6,
        -p.B * p.d0 * p.h + p.B * p.h ^ 2 + p.chi * p.delta - p.t5,
        -p.chi * p.d0 * p.h + p.chi * p.h ^ 2 - p.t3] := by
    have hHL0 : H_drop p * L0_drop p - T_drop p =
        C (p.h * p.delta) * X ^ 8 +
        C (p.B * p.eps - p.t6) * X ^ 6 +
        C (p.chi * p.delta - p.t5) * X ^ 5 +
        C (p.chi * p.eps) * X ^ 4 +
        C (-p.t3) * X ^ 3 := by
      unfold H_drop T_drop L0_drop Q_poly S_poly
        PrefixParams.g PrefixParams.delta PrefixParams.eps
      simp only [map_add, map_sub, map_neg, map_mul]
      ring
    rw [hHL0]
    ext i; revert i; refine fin3_cases ?_ ?_ ?_ <;> (
      rw [pi8653_apply]
      unfold H_drop PrefixParams.delta
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      norm_num
      ring)
  have hzero : K_drop p (eplusPoly (c 0) (c 1) (c 2)) = 0 := by
    rw [hK_aff, hB0]
    ext i; revert i; refine fin3_cases ?_ ?_ ?_ <;> (
      dsimp only [c, L_star_coords]
      simp only [Pi.add_apply, Pi.zero_apply, J_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hD0]
      unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
      ring)
  refine ⟨hzero, fun lQ lS lX hKl => ?_⟩
  have hdiff : (J_mat p p.delta p.eps).mulVec ![lQ - c 0, lS - c 1, lX - c 2] = 0 := by
    have h1 := hKl; rw [hK_aff] at h1
    have h2 := hzero; rw [hK_aff] at h2
    ext i
    have hi1 := congrFun h1 i
    have hi2 := congrFun h2 i
    simp only [Pi.add_apply, Pi.zero_apply, J_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi1 hi2 ⊢
    linarith
  have hd0 := congrFun hdiff 0
  have hd1 := congrFun hdiff 1
  have hd2 := congrFun hdiff 2
  simp only [Pi.zero_apply, J_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hd0 hd1 hd2
  have hq0 : (lQ - c 0) * (-p.D0_drop) = 0 := by
    unfold PrefixParams.D0_drop PrefixParams.D_guard
    calc (lQ - c 0) * -(p.chi - p.h * p.eps - p.B * p.delta + 2 * p.delta * p.eps)
        = ((p.delta - p.h) * (lQ - c 0) + 1 * (lS - c 1) + 0 * (lX - c 2)) * (-p.eps) +
          ((p.eps - p.B) * (lQ - c 0) + 0 * (lS - c 1) + 1 * (lX - c 2)) * (-p.delta) +
          (-p.chi * (lQ - c 0) + p.eps * (lS - c 1) + p.delta * (lX - c 2)) := by ring
      _ = 0 * (-p.eps) + 0 * (-p.delta) + 0 := by rw [hd0, hd1, hd2]
      _ = 0 := by ring
  have hlQ : lQ - c 0 = 0 := (mul_eq_zero.mp hq0).resolve_right (neg_ne_zero.mpr hD0)
  rw [hlQ, mul_zero, zero_add] at hd0 hd1
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The B-seam coordinate map `(τ, v₀, v₁, v₂) ↦ (1/τ, τ v₀, τ v₁, τ v₂)` (`DROP-B` §3 line 200). -/
def seamCoordMap (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1 / x 0, x 0 * x 1, x 0 * x 2, x 0 * x 3]

/-- Exact `4 × 4` Jacobian matrix of `seamCoordMap` at `![τ, v₀, v₁, v₂]`. -/
def seamJacobian (τ : ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-(1 / τ ^ 2), 0, 0, 0],
    ![v 0, τ, 0, 0],
    ![v 1, 0, τ, 0],
    ![v 2, 0, 0, τ]]

/-- Every entry `(i, j)` of `seamJacobian τ v` is the true partial derivative of `seamCoordMap`
at `![τ, v 0, v 1, v 2]` (`τ ≠ 0`). -/
theorem hasDerivAt_seamCoordMap_entries {τ : ℝ} (hτ : τ ≠ 0) (v : Fin 3 → ℝ)
    (i j : Fin 4) :
    HasDerivAt
      (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) j t) i)
      (seamJacobian τ v i j)
      ((![τ, v 0, v 1, v 2] : Fin 4 → ℝ) j) := by
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 0 t) 0) =
        (fun t => t⁻¹) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian, one_div] using hasDerivAt_inv hτ
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 1 t) 0) =
        (fun _ => 1 / τ) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian] using hasDerivAt_const (v 0) (1 / τ)
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 2 t) 0) =
        (fun _ => 1 / τ) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian] using hasDerivAt_const (v 1) (1 / τ)
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 3 t) 0) =
        (fun _ => 1 / τ) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian] using hasDerivAt_const (v 2) (1 / τ)
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 0 t) 1) =
        (fun t => t * v 0) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian] using (hasDerivAt_id τ).mul_const (v 0)
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 1 t) 1) =
        (fun t => τ * t) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian] using (hasDerivAt_id (v 0)).const_mul τ
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 2 t) 1) =
        (fun _ => τ * v 0) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian] using hasDerivAt_const (v 1) (τ * v 0)
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 3 t) 1) =
        (fun _ => τ * v 0) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian] using hasDerivAt_const (v 2) (τ * v 0)
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 0 t) 2) =
        (fun t => t * v 1) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian] using (hasDerivAt_id τ).mul_const (v 1)
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 1 t) 2) =
        (fun _ => τ * v 1) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian] using hasDerivAt_const (v 0) (τ * v 1)
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 2 t) 2) =
        (fun t => τ * t) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian] using (hasDerivAt_id (v 1)).const_mul τ
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 3 t) 2) =
        (fun _ => τ * v 1) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian] using hasDerivAt_const (v 2) (τ * v 1)
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 0 t) 3) =
        (fun t => t * v 2) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian] using (hasDerivAt_id τ).mul_const (v 2)
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 1 t) 3) =
        (fun _ => τ * v 2) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian] using hasDerivAt_const (v 0) (τ * v 2)
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 2 t) 3) =
        (fun _ => τ * v 2) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian] using hasDerivAt_const (v 1) (τ * v 2)
  · have hfun : (fun t => seamCoordMap (Function.update (![τ, v 0, v 1, v 2] : Fin 4 → ℝ) 3 t) 3) =
        (fun t => τ * t) := by funext t; simp [seamCoordMap]
    rw [hfun]; simpa [seamJacobian] using (hasDerivAt_id (v 2)).const_mul τ

/-- `DROP-B` §3 line 249 & `DROP-UNION` §4 line 170:
The Jacobian determinant of `(τ, v) ↦ (1/τ, τ v)` equals `-τ`. -/
theorem det_seamJacobian {τ : ℝ} (hτ : τ ≠ 0) (v : Fin 3 → ℝ) :
    (seamJacobian τ v).det = -τ := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  simp only [seamJacobian, Matrix.submatrix_apply, Matrix.det_fin_three,
    Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2,
    Fin.val_zero, pow_zero,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hτ]
  ring

/-- `DROP-B` §3 lines 248–256: `det (seamJacobian τ v) = -τ` flips sign across `τ = 0`. -/
theorem seamJacobian_orientation_reversal {τ : ℝ} (hτ : 0 < τ) (v : Fin 3 → ℝ) :
    (seamJacobian τ v).det < 0 ∧ 0 < (seamJacobian (-τ) v).det := by
  rw [det_seamJacobian hτ.ne' v, det_seamJacobian (neg_ne_zero.mpr hτ.ne') v, neg_neg]
  exact ⟨neg_lt_zero.mpr hτ, hτ⟩

/-- `DROP-B` §3 eq. (4): for `τ ≠ 0`, `c = 1/τ`, `K(L) = τ • v`, and `ψ = c L₀ + ψ₀`,
`M_B(ρ, ψ, L)` agrees modulo `V` with `M_B_seam_poly p ρ ψ₀ L (polyOf3 v)`. -/
theorem seam_M_mod_V_congruence (p : PrefixParams) {τ : ℝ} (hτ : τ ≠ 0)
    (ρ : ℝ) (ψ0 : ℝ[X]) {lQ lS lX : ℝ} (v : Fin 3 → ℝ)
    (hK : K_drop p (eplusPoly lQ lS lX) = τ • v) :
    let L := eplusPoly lQ lS lX
    let ψ := C (1 / τ) * L0_drop p + ψ0
    M_B_poly p ρ ψ L - M_B_seam_poly p ρ ψ0 L (polyOf3 v) ∈ V_sub p := by
  intro L ψ
  let R := (H_drop p + L) * L0_drop p - T_drop p
  have hsplit : M_B_poly p ρ ψ L - M_B_seam_poly p ρ ψ0 L (polyOf3 v) =
      (1 / τ) • (R - polyOf3 (pi8653 p R)) + (1 / τ) • vBasis p 5 := by
    have hpiR : pi8653 p R = τ • v := hK
    have hpoly : (1 / τ) • polyOf3 (τ • v) = polyOf3 v := by
      unfold polyOf3
      rw [poly_smul]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      have h1 : C (1 / τ) * C τ = (1 : ℝ[X]) := by rw [← map_mul]; field_simp [hτ]; exact map_one C
      calc C (1 / τ) * (C τ * C (v 0) * X ^ 6 + C τ * C (v 1) * X ^ 5 + C τ * C (v 2) * X ^ 3)
          = (C (1 / τ) * C τ) * C (v 0) * X ^ 6 + (C (1 / τ) * C τ) * C (v 1) * X ^ 5 +
            (C (1 / τ) * C τ) * C (v 2) * X ^ 3 := by ring
        _ = polyOf3 v := by rw [h1]; unfold polyOf3; ring
    rw [hpiR, smul_sub, hpoly, vb5_eq]
    dsimp only [M_B_poly, M_B_seam_poly, ψ, R]
    simp only [poly_smul]
    ring
  rw [hsplit]
  obtain ⟨hR_cap, hR_7⟩ := H_add_L_mul_L0_sub_T_cap_no7 p lQ lS lX
  have hR_mem : R - polyOf3 (pi8653 p R) ∈ V_sub p := sub_polyOf3_pi8653_mem_V p hR_cap hR_7
  have hT_mem : vBasis p 5 ∈ V_sub p := Submodule.subset_span ⟨5, rfl⟩
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hR_mem) (Submodule.smul_mem _ _ hT_mem)

/-- `DROP-B` §3 lines 233–241 (Seam `u`-recovery kernel impossibility):
When `K(L_*) = 0`, `(H + L_*) m - polyOf3 v ∉ V_sub p` for all `m ∈ V₈⁺` and `v ≠ 0`. -/
theorem seam_u_kernel_impossible (p : PrefixParams) {lQ lS lX : ℝ}
    (hK0 : K_drop p (eplusPoly lQ lS lX) = 0)
    {m : ℝ[X]} (hm : m ∈ V8Plus_sub p)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    (H_drop p + eplusPoly lQ lS lX) * m - polyOf3 v ∉ V_sub p := by
  rw [mem_V8Plus_iff] at hm
  rcases hm with ⟨cH, mQ, mS, mX, rfl⟩
  intro hmem
  obtain ⟨hcap12, _, _⟩ := mem_V_sub_props p hmem
  have hexp16 : (H_drop p + eplusPoly lQ lS lX) * (C cH * H_drop p + eplusPoly mQ mS mX) - polyOf3 v =
      C cH * X ^ 16 +
      ((H_drop p + eplusPoly lQ lS lX) * (C cH * H_drop p + eplusPoly mQ mS mX) -
        polyOf3 v - C cH * X ^ 16) := by ring
  have hrem14 : HasCap 14
      ((H_drop p + eplusPoly lQ lS lX) * (C cH * H_drop p + eplusPoly mQ mS mX) -
        polyOf3 v - C cH * X ^ 16) := by
    have heq : (H_drop p + eplusPoly lQ lS lX) * (C cH * H_drop p + eplusPoly mQ mS mX) -
        polyOf3 v - C cH * X ^ 16 =
        C (2*cH*p.h) * X ^ 14 +
        C (2*p.B*cH) * X ^ 13 +
        C (cH*p.h ^ 2 + cH*lQ + mQ) * X ^ 12 +
        C (2*p.B*cH*p.h + 2*cH*p.chi) * X ^ 11 +
        C (p.B ^ 2*cH + cH*p.h*lQ + cH*lS + p.h*mQ + mS) * X ^ 10 +
        C (p.B*cH*lQ + p.B*mQ + 2*cH*p.chi*p.h + cH*lX + mX) * X ^ 9 +
        C (2*p.B*cH*p.chi + cH*p.h*lS + p.h*mS + lQ*mQ) * X ^ 8 +
        C (p.B*cH*lS + p.B*mS + cH*p.chi*lQ + cH*p.h*lX + p.chi*mQ + p.h*mX) * X ^ 7 +
        C (p.B*cH*lX + p.B*mX + cH*p.chi ^ 2 + lQ*mS + lS*mQ - v 0) * X ^ 6 +
        C (cH*p.chi*lS + p.chi*mS + lQ*mX + lX*mQ - v 1) * X ^ 5 +
        C (cH*p.chi*lX + p.chi*mX + lS*mS) * X ^ 4 +
        C (lS*mX + lX*mS - v 2) * X ^ 3 +
        C (lX*mX) * X ^ 2 := by
      unfold H_drop eplusPoly polyOf3 Q_poly S_poly
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [heq]
    repeat (first
      | refine hasCap_add ?_ ?_
      | exact hasCap_C_mul _ (hasCap_X_pow 14)
      | exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow _)))
  have hcH : cH = 0 := by
    have h16 := hcap12 16 (by decide)
    rw [hexp16, Polynomial.coeff_add, hrem14 16 (by decide), add_zero,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h16
    norm_num at h16
    exact h16
  subst hcH
  let P_sub := ((H_drop p + eplusPoly lQ lS lX) * (C 0 * H_drop p + eplusPoly mQ mS mX) - polyOf3 v) -
      mQ • T_drop p
  have hT_V : T_drop p ∈ V_sub p := by rw [← vb5_eq]; exact Submodule.subset_span ⟨5, rfl⟩
  have hP_mem : P_sub ∈ V_sub p :=
    Submodule.sub_mem _ hmem (Submodule.smul_mem _ mQ hT_V)
  have hP_exp : P_sub =
      C (-p.d0*mQ + p.h*mQ + mS) * X ^ 10 +
        C (p.B*mQ - p.f*mQ + mX) * X ^ 9 +
        C (p.h*mS + lQ*mQ) * X ^ 8 +
        C (-p.B*p.d0*mQ + 2*p.B*p.h*mQ + p.B*mS - p.f*p.h*mQ + p.h*mX) * X ^ 7 +
        C (p.B*mX + lQ*mS + lS*mQ - mQ*p.t6 - v 0) * X ^ 6 +
        C (p.chi*mS + lQ*mX + lX*mQ - mQ*p.t5 - v 1) * X ^ 5 +
        C (p.chi*mX + lS*mS) * X ^ 4 +
        C (lS*mX + lX*mS - mQ*p.t3 - v 2) * X ^ 3 +
        C (lX*mX) * X ^ 2 := by
    dsimp only [P_sub]
    rw [poly_smul]
    unfold H_drop T_drop eplusPoly polyOf3 Q_poly S_poly
      PrefixParams.g PrefixParams.delta PrefixParams.eps
    simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, map_zero]
    ring
  have hP_12 : P_sub.coeff 12 = 0 := by
    rw [hP_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num
  obtain ⟨_, _, hP_zero⟩ := mem_V_sub_props p hP_mem
  obtain ⟨h10, h9, _, hpi0⟩ := hP_zero hP_12
  have hmS : mS = mQ * p.delta := by
    rw [hP_exp] at h10
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h10
    norm_num at h10
    unfold PrefixParams.delta
    linarith
  have hmX : mX = mQ * p.eps := by
    rw [hP_exp] at h9
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h9
    norm_num at h9
    unfold PrefixParams.eps
    linarith
  have hP_eq : P_sub = mQ • ((H_drop p + eplusPoly lQ lS lX) * L0_drop p - T_drop p) - polyOf3 v := by
    dsimp only [P_sub]
    rw [hmS, hmX]
    unfold eplusPoly L0_drop
    simp only [poly_smul, map_mul, map_zero]
    ring
  rw [hP_eq, map_sub, map_smul] at hpi0
  change mQ • K_drop p (eplusPoly lQ lS lX) - pi8653 p (polyOf3 v) = 0 at hpi0
  rw [hK0, smul_zero, zero_sub, pi8653_polyOf3, neg_eq_zero] at hpi0
  exact hv hpi0

/-! ### Part III: C-Edge and A-Edge Square Formulas, Escape Classification & Half-Space Charts
(`DROP-FLAG` §4 & `DROP-UNION` §2) -/

def A_cEdge (p : PrefixParams) : Fin 3 → ℝ :=
  (J_mat p p.delta p.eps).mulVec ![1, p.delta, p.eps]

def C1_cEdge (p : PrefixParams) : Fin 3 → ℝ :=
  (J_mat p p.delta p.eps).mulVec ![0, 1, 0]

def C2_cEdge (p : PrefixParams) : Fin 3 → ℝ :=
  (J_mat p p.delta p.eps).mulVec ![0, 0, 1]

def B0_cEdge (p : PrefixParams) : Fin 3 → ℝ :=
  pi8653 p (H_drop p * L0_drop p - T_drop p)

/-- `DROP-UNION` §2 lines 86–96: C-edge square residual identity. -/
theorem cEdge_square_residual (p : PrefixParams) (j k l m1 : ℝ) :
    let N := C j * H_drop p + C k * L0_drop p + C l * S_poly + C m1 * X
    let R := N ^ 2 - (C (j ^ 2) * H_drop p ^ 2 + C (2 * j * l) * (H_drop p * S_poly) +
      C (2 * j * m1) * (H_drop p * X) + C (2 * j * k) * T_drop p)
    HasCap 8 R ∧ R.coeff 7 = 0 ∧
    pi8653 p R =
      (k ^ 2) • A_cEdge p + (2 * k) • (j • B0_cEdge p + l • C1_cEdge p + m1 • C2_cEdge p) +
      ![0, 0, 2 * l * m1] := by
  intro N R
  have hR_exp : R =
      C (2 * j * k * p.h * p.delta + k ^ 2) * X ^ 8 +
      C (2 * j * k * (p.B * p.eps - p.t6) + 2 * k ^ 2 * p.delta + 2 * k * l) * X ^ 6 +
      C (2 * j * k * (p.chi * p.delta - p.t5) + 2 * k ^ 2 * p.eps + 2 * k * m1) * X ^ 5 +
      C (2 * j * k * p.chi * p.eps + k ^ 2 * p.delta ^ 2 + 2 * k * l * p.delta + l ^ 2) * X ^ 4 +
      C (-2 * j * k * p.t3 + 2 * k ^ 2 * p.delta * p.eps + 2 * k * l * p.eps +
          2 * k * m1 * p.delta + 2 * l * m1) * X ^ 3 +
      C (k ^ 2 * p.eps ^ 2 + 2 * k * m1 * p.eps + m1 ^ 2) * X ^ 2 := by
    dsimp only [R, N]
    unfold H_drop T_drop L0_drop Q_poly S_poly
      PrefixParams.g PrefixParams.delta PrefixParams.eps
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    ring
  have hHL0 : H_drop p * L0_drop p - T_drop p =
      C (p.h * p.delta) * X ^ 8 +
      C (p.B * p.eps - p.t6) * X ^ 6 +
      C (p.chi * p.delta - p.t5) * X ^ 5 +
      C (p.chi * p.eps) * X ^ 4 +
      C (-p.t3) * X ^ 3 := by
    unfold H_drop T_drop L0_drop Q_poly S_poly
      PrefixParams.g PrefixParams.delta PrefixParams.eps
    simp only [map_add, map_sub, map_neg, map_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hR_exp]
    repeat (first
      | refine hasCap_add ?_ ?_
      | exact hasCap_C_mul _ (hasCap_X_pow 8)
      | exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow _)))
  · rw [hR_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num
  · rw [hR_exp]
    unfold B0_cEdge
    rw [hHL0]
    ext i; revert i; refine fin3_cases ?_ ?_ ?_ <;> (
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        A_cEdge, C1_cEdge, C2_cEdge, pi8653_apply, J_mat, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      unfold H_drop
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      norm_num
      ring)

/-- `DROP-UNION` §2 line 97: `det [A, C₁, C₂] = -D₀`. -/
theorem det_cEdge_basis (p : PrefixParams) :
    (Matrix.transpose (Matrix.of ![A_cEdge p, C1_cEdge p, C2_cEdge p])).det = -p.D0_drop := by
  rw [Matrix.det_transpose, Matrix.det_fin_three]
  simp only [A_cEdge, C1_cEdge, C2_cEdge, J_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    PrefixParams.D0_drop, PrefixParams.D_guard,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `DROP-UNION` §2 lines 104–106 (C-edge projective escape classification):
Under `2 χ ≠ h B`, `(j H + k Q + l S + m₁ X)² ∈ V_sub p ↔ j = 0 ∧ k = 0 ∧ l * m1 = 0`. -/
theorem cEdge_escape_iff (p : PrefixParams) (hchi : 2 * p.chi ≠ p.h * p.B)
    (j k l m1 : ℝ) :
    (C j * H_drop p + C k * Q_poly + C l * S_poly + C m1 * X) ^ 2 ∈ V_sub p ↔
      j = 0 ∧ k = 0 ∧ l * m1 = 0 := by
  constructor
  · intro hmem
    obtain ⟨hcap12, _, hzero⟩ := mem_V_sub_props p hmem
    have hN_sq : (C j * H_drop p + C k * Q_poly + C l * S_poly + C m1 * X) ^ 2 =
        C (j ^ 2) * X ^ 16 +
        C (2*p.h*j ^ 2) * X ^ 14 +
        C (2*p.B*j ^ 2) * X ^ 13 +
        C (p.h ^ 2*j ^ 2 + 2*j*k) * X ^ 12 +
        C (2*p.B*p.h*j ^ 2 + 2*p.chi*j ^ 2) * X ^ 11 +
        C (p.B ^ 2*j ^ 2 + 2*p.h*j*k + 2*j*l) * X ^ 10 +
        C (2*p.B*j*k + 2*p.chi*p.h*j ^ 2 + 2*j*m1) * X ^ 9 +
        C (2*p.B*p.chi*j ^ 2 + 2*p.h*j*l + k ^ 2) * X ^ 8 +
        C (2*p.B*j*l + 2*p.chi*j*k + 2*p.h*j*m1) * X ^ 7 +
        C (2*p.B*j*m1 + p.chi ^ 2*j ^ 2 + 2*k*l) * X ^ 6 +
        C (2*p.chi*j*l + 2*k*m1) * X ^ 5 +
        C (2*p.chi*j*m1 + l ^ 2) * X ^ 4 +
        C (2*l*m1) * X ^ 3 +
        C (m1 ^ 2) * X ^ 2 := by
      unfold H_drop Q_poly S_poly
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    have hj : j = 0 := by
      have h16 := hcap12 16 (by decide)
      rw [hN_sq] at h16
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h16
      norm_num at h16
      exact h16
    subst hj
    have hN0_sq : (C 0 * H_drop p + C k * Q_poly + C l * S_poly + C m1 * X) ^ 2 =
        C (k ^ 2) * X ^ 8 + C (2 * k * l) * X ^ 6 + C (2 * k * m1) * X ^ 5 +
        C (l ^ 2) * X ^ 4 + C (2 * l * m1) * X ^ 3 + C (m1 ^ 2) * X ^ 2 := by
      unfold H_drop Q_poly S_poly
      simp only [map_mul, map_pow, map_ofNat, map_zero]
      ring
    have h12 : ((C 0 * H_drop p + C k * Q_poly + C l * S_poly + C m1 * X) ^ 2).coeff 12 = 0 := by
      rw [hN0_sq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      norm_num
    obtain ⟨_, _, _, hpi0⟩ := hzero h12
    rw [hN0_sq] at hpi0
    have hpi_0 := congrFun hpi0 0
    have hpi_1 := congrFun hpi0 1
    have hpi_2 := congrFun hpi0 2
    simp only [pi8653_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpi_0 hpi_1 hpi_2
    unfold H_drop at hpi_0 hpi_1 hpi_2
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hpi_0 hpi_1 hpi_2
    norm_num at hpi_0 hpi_1 hpi_2
    have hk : k = 0 := by
      by_contra hk_ne
      have e2 : k * p.h = 2 * l := by
        have : k * (2 * l - k * p.h) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left hk_ne
        linarith
      have e3 : k * p.B = 2 * m1 := by
        have : k * (2 * m1 - k * p.B) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left hk_ne
        linarith
      have hrel : k ^ 2 * (2 * p.chi - p.h * p.B) = 0 := by
        calc k ^ 2 * (2 * p.chi - p.h * p.B)
            = 2 * (k ^ 2 * p.chi) - (k * p.h) * (k * p.B) := by ring
          _ = 2 * (2 * l * m1) - (2 * l) * (2 * m1) := by rw [e2, e3]; linarith
          _ = 0 := by ring
      have hchi0 := (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 2 hk_ne)
      exact hchi (by linarith)
    subst hk
    exact ⟨rfl, rfl, by linarith⟩
  · rintro ⟨rfl, rfl, hlm⟩
    have hexp : (C 0 * H_drop p + C 0 * Q_poly + C l * S_poly + C m1 * X) ^ 2 =
        (l ^ 2) • vBasis p 3 + (m1 ^ 2) • vBasis p 2 + C (2 * (l * m1)) * X ^ 3 := by
      rw [vb3_eq, vb2_eq]; unfold Q_poly S_poly; simp only [poly_smul, map_zero, map_mul, map_pow, map_ofNat]; ring
    rw [hexp, hlm, mul_zero, map_zero, zero_mul, add_zero]
    have hb : ∀ idx : Fin 6, vBasis p idx ∈ V_sub p := fun idx => Submodule.subset_span ⟨idx, rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hb 3)) (Submodule.smul_mem _ _ (hb 2))

/-- `DROP-FLAG` §4 lines 279–284 (5-variable A-edge projective escape classification):
Under `D₀ ≠ 0` and `2 χ ≠ h B`, `(q T + j H + k Q + l S + m₁ X)² ∈ V ⊔ ℝ·M_A ↔ q = 0 ∧ j = 0 ∧ k = 0 ∧ l * m1 = 0`. -/
theorem aEdge_escape_iff (p : PrefixParams) (hD0 : p.D0_drop ≠ 0) (hchi : 2 * p.chi ≠ p.h * p.B)
    (a b ω pQ pS pX q j k l m1 : ℝ) :
    let M_A := M_A_poly p a b ω (eplusPoly pQ pS pX)
    (C q * T_drop p + C j * H_drop p + C k * Q_poly + C l * S_poly + C m1 * X) ^ 2 ∈
      V_sub p ⊔ Submodule.span ℝ ({M_A} : Set ℝ[X]) ↔
      q = 0 ∧ j = 0 ∧ k = 0 ∧ l * m1 = 0 := by
  intro M_A
  constructor
  · intro hmem
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨v, hv, w, hw, hvw⟩
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨lam, rfl⟩
    obtain ⟨hv_cap12, hv_11, _⟩ := mem_V_sub_props p hv
    have hMA_cap16 : HasCap 16 M_A := by
      dsimp only [M_A, M_A_poly]
      refine hasCap_mul ?_ (hasCap_monicQuartic a b)
      exact hasCap_add
        (hasCap_add (hasCap_T p) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
        (hasCap_mono (by decide) (hasCap_eplus pQ pS pX))
    have hRHS_24 : (v + lam • M_A).coeff 24 = 0 := by
      rw [Polynomial.coeff_add, poly_coeff_smul, hv_cap12 24 (by decide), hMA_cap16 24 (by decide)]
      ring
    have hLHS_24 : ((C q * T_drop p + C j * H_drop p + C k * Q_poly + C l * S_poly + C m1 * X) ^ 2).coeff 24 = q ^ 2 := by
      let R8 := C j * H_drop p + C k * Q_poly + C l * S_poly + C m1 * X
      have hR8 : HasCap 8 R8 :=
        hasCap_add
          (hasCap_add
            (hasCap_add (hasCap_C_mul _ (hasCap_H p)) (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_Q)))
            (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_S)))
          (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_X))
      have hsplit : (C q * T_drop p + C j * H_drop p + C k * Q_poly + C l * S_poly + C m1 * X) ^ 2 =
          (C q * T_drop p) * (C q * T_drop p) + (C (2 * q) * T_drop p * R8 + R8 * R8) := by
        dsimp only [R8]; simp only [map_mul, map_ofNat]; ring
      have hlow20 : HasCap 20 (C (2 * q) * T_drop p * R8 + R8 * R8) :=
        hasCap_add (hasCap_mul (hasCap_C_mul _ (hasCap_T p)) hR8)
          (hasCap_mono (by decide) (hasCap_mul hR8 hR8))
      rw [hsplit, Polynomial.coeff_add, hlow20 24 (by decide), add_zero]
      change ((C q * T_drop p) * (C q * T_drop p)).coeff (12 + 12) = q ^ 2
      rw [coeff_top_mul (hasCap_C_mul _ (hasCap_T p)) (hasCap_C_mul _ (hasCap_T p)),
        Polynomial.coeff_C_mul, coeff_T_12]; ring
    have hq2 : q ^ 2 = 0 := by rw [← hLHS_24, ← hvw, hRHS_24]
    have hq : q = 0 := sq_eq_zero_iff.mp hq2
    subst hq
    have hv_eq : v = (C 0 * T_drop p + C j * H_drop p + C k * Q_poly + C l * S_poly + C m1 * X) ^ 2 - lam • M_A := by
      ext r; have hr := congrArg (fun P => P.coeff r) hvw
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub] at hr ⊢; linarith
    have hrem10 : HasCap 10
        ((C 0 * T_drop p + C j * H_drop p + C k * Q_poly + C l * S_poly + C m1 * X) ^ 2 - lam • M_A -
          (C (j ^ 2 - lam) * X ^ 16 + C (2 * j ^ 2 * p.h - lam * (p.d0 + a)) * X ^ 14 +
            C (2 * j ^ 2 * p.B - lam * (p.f + b)) * X ^ 13 +
            C (j ^ 2 * p.h ^ 2 + 2 * j * k - lam * (p.d0 * a + ω)) * X ^ 12 +
            C (2 * j ^ 2 * p.h * p.B + 2 * j ^ 2 * p.chi - lam * (p.g + p.d0 * b + p.f * a)) * X ^ 11)) := by
      have heq10 :
          (C 0 * T_drop p + C j * H_drop p + C k * Q_poly + C l * S_poly + C m1 * X) ^ 2 - lam • M_A -
            (C (j ^ 2 - lam) * X ^ 16 + C (2 * j ^ 2 * p.h - lam * (p.d0 + a)) * X ^ 14 +
              C (2 * j ^ 2 * p.B - lam * (p.f + b)) * X ^ 13 +
              C (j ^ 2 * p.h ^ 2 + 2 * j * k - lam * (p.d0 * a + ω)) * X ^ 12 +
              C (2 * j ^ 2 * p.h * p.B + 2 * j ^ 2 * p.chi - lam * (p.g + p.d0 * b + p.f * a)) * X ^ 11) =
          C (p.B ^ 2*j ^ 2 - a*lam*ω - b*p.f*lam + 2*p.h*j*k - p.h*lam*ω + 2*j*l - lam*p.t6) * X ^ 10 +
        C (-p.B*a*p.d0*lam + 2*p.B*a*p.h*lam + 2*p.B*j*k - p.B*lam*ω - a*p.chi*lam - a*p.f*p.h*lam - b*lam*ω + 2*p.chi*p.h*j ^ 2 + 2*j*m1 - lam*p.t5) * X ^ 9 +
        C (-p.B*b*p.d0*lam + 2*p.B*b*p.h*lam + 2*p.B*p.chi*j ^ 2 - a*p.h*lam*ω - a*lam*p.t6 - b*p.chi*lam - b*p.f*p.h*lam + 2*p.h*j*l + k ^ 2 - lam*pQ) * X ^ 8 +
        C (-p.B*a*lam*ω + 2*p.B*j*l - a*lam*p.t5 - b*p.h*lam*ω - b*lam*p.t6 + 2*p.chi*j*k - p.chi*lam*ω + 2*p.h*j*m1 - lam*p.t3) * X ^ 7 +
        C (-p.B*b*lam*ω + 2*p.B*j*m1 - a*lam*pQ - b*lam*p.t5 + p.chi ^ 2*j ^ 2 + 2*k*l - lam*pS) * X ^ 6 +
        C (-a*p.chi*lam*ω - a*lam*p.t3 - b*lam*pQ + 2*p.chi*j*l + 2*k*m1 - lam*pX) * X ^ 5 +
        C (-a*lam*pS - b*p.chi*lam*ω - b*lam*p.t3 + 2*p.chi*j*m1 + l ^ 2) * X ^ 4 +
        C (-a*lam*pX - b*lam*pS + 2*l*m1) * X ^ 3 +
        C (-b*lam*pX + m1 ^ 2) * X ^ 2 := by
        dsimp only [M_A, M_A_poly]
        rw [poly_smul]
        unfold T_drop H_drop monicQuartic eplusPoly Q_poly S_poly PrefixParams.g PrefixParams.delta PrefixParams.eps
        simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, map_zero]
        ring
      rw [heq10]
      repeat (first
        | refine hasCap_add ?_ ?_
        | exact hasCap_C_mul _ (hasCap_X_pow 10)
        | exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow _)))
    have eval_v : ∀ r : ℕ, 10 < r →
        v.coeff r = (C (j ^ 2 - lam) * X ^ 16 + C (2 * j ^ 2 * p.h - lam * (p.d0 + a)) * X ^ 14 +
          C (2 * j ^ 2 * p.B - lam * (p.f + b)) * X ^ 13 +
          C (j ^ 2 * p.h ^ 2 + 2 * j * k - lam * (p.d0 * a + ω)) * X ^ 12 +
          C (2 * j ^ 2 * p.h * p.B + 2 * j ^ 2 * p.chi - lam * (p.g + p.d0 * b + p.f * a)) * X ^ 11).coeff r := by
      intro r hr
      rw [hv_eq]
      exact sub_eq_zero.mp (show (_ : ℝ) - _ = 0 by rw [← Polynomial.coeff_sub]; exact hrem10 r hr)
    have h16 := hv_cap12 16 (by decide); rw [eval_v 16 (by decide)] at h16
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h16; norm_num at h16
    have h14 := hv_cap12 14 (by decide); rw [eval_v 14 (by decide)] at h14
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h14; norm_num at h14
    have h13 := hv_cap12 13 (by decide); rw [eval_v 13 (by decide)] at h13
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h13; norm_num at h13
    have h11 := hv_11; rw [eval_v 11 (by decide)] at h11
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h11; norm_num at h11
    have hlam : lam = j ^ 2 := by linarith
    have hj : j = 0 := by
      by_contra hj_ne
      have hj2_ne : j ^ 2 ≠ 0 := pow_ne_zero 2 hj_ne
      rw [hlam] at h14 h13 h11
      have ha : a = 2 * p.h - p.d0 := by
        have : j ^ 2 * (2 * p.h - (p.d0 + a)) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left hj2_ne
        linarith
      have hb : b = 2 * p.B - p.f := by
        have : j ^ 2 * (2 * p.B - (p.f + b)) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left hj2_ne
        linarith
      rw [ha, hb] at h11
      have hD0_z : j ^ 2 * p.D0_drop = 0 := by
        unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
        unfold PrefixParams.g PrefixParams.delta PrefixParams.eps at h11
        linarith
      exact hD0 ((mul_eq_zero.mp hD0_z).resolve_left hj2_ne)
    subst hj
    have hlam0 : lam = 0 := by rw [hlam]; ring
    subst hlam0
    simp only [zero_smul, add_zero, map_zero, zero_mul, zero_add] at hvw
    rw [hvw] at hv
    have hv' : (C 0 * H_drop p + C k * Q_poly + C l * S_poly + C m1 * X) ^ 2 ∈ V_sub p := by
      simpa using hv
    obtain ⟨_, hk0, hlm0⟩ := (cEdge_escape_iff p hchi 0 k l m1).mp hv'
    exact ⟨rfl, rfl, hk0, hlm0⟩
  · rintro ⟨rfl, rfl, rfl, hlm⟩
    refine Submodule.mem_sup_left ?_
    have hV := (cEdge_escape_iff p hchi 0 0 l m1).mpr ⟨rfl, rfl, hlm⟩
    simpa using hV

/-- `DROP-UNION` §2 lines 106–107: multiplication by `X` is injective modulo `V` on `⟨H, Q, S⟩`. -/
theorem cEdge_X_mul_complement_injective (p : PrefixParams) {kH kQ kS : ℝ}
    (hmem : X * (C kH * H_drop p + C kQ * Q_poly + C kS * S_poly) ∈ V_sub p) :
    kH = 0 ∧ kQ = 0 ∧ kS = 0 := by
  obtain ⟨_, _, hzero⟩ := mem_V_sub_props p hmem
  have hexp : X * (C kH * H_drop p + C kQ * Q_poly + C kS * S_poly) =
      C kH * X ^ 9 + C (kH * p.h) * X ^ 7 + C (kH * p.B) * X ^ 6 + C kQ * X ^ 5 +
      C (kH * p.chi) * X ^ 4 + C kS * X ^ 3 := by
    unfold H_drop Q_poly S_poly; simp only [map_mul]; ring
  have h12 : (X * (C kH * H_drop p + C kQ * Q_poly + C kS * S_poly)).coeff 12 = 0 := by
    rw [hexp]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
  obtain ⟨_, h9, _, hpi0⟩ := hzero h12
  have hkH : kH = 0 := by
    rw [hexp] at h9
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h9
    norm_num at h9; exact h9
  subst hkH
  have hpi1 := congrFun hpi0 1
  have hpi2 := congrFun hpi0 2
  rw [hexp] at hpi1 hpi2
  simp only [pi8653_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    H_drop, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hpi1 hpi2
  norm_num at hpi1 hpi2
  exact ⟨rfl, by linarith, by linarith⟩

/-- `DROP-UNION` §2 lines 106–107: multiplication by `S` is injective modulo `V` on `⟨H, Q, X⟩`. -/
theorem cEdge_S_mul_complement_injective (p : PrefixParams) {kH kQ kX : ℝ}
    (hmem : S_poly * (C kH * H_drop p + C kQ * Q_poly + C kX * X) ∈ V_sub p) :
    kH = 0 ∧ kQ = 0 ∧ kX = 0 := by
  obtain ⟨_, _, hzero⟩ := mem_V_sub_props p hmem
  have hexp : S_poly * (C kH * H_drop p + C kQ * Q_poly + C kX * X) =
      C kH * X ^ 10 + C (kH * p.h) * X ^ 8 + C (kH * p.B) * X ^ 7 + C kQ * X ^ 6 +
      C (kH * p.chi) * X ^ 5 + C kX * X ^ 3 := by
    unfold H_drop Q_poly S_poly; simp only [map_mul]; ring
  have h12 : (S_poly * (C kH * H_drop p + C kQ * Q_poly + C kX * X)).coeff 12 = 0 := by
    rw [hexp]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
  obtain ⟨h10, _, _, hpi0⟩ := hzero h12
  have hkH : kH = 0 := by
    rw [hexp] at h10
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h10
    norm_num at h10; exact h10
  subst hkH
  have hpi0_0 := congrFun hpi0 0
  have hpi0_2 := congrFun hpi0 2
  rw [hexp] at hpi0_0 hpi0_2
  simp only [pi8653_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val,
    H_drop, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hpi0_0 hpi0_2
  norm_num at hpi0_0 hpi0_2
  exact ⟨rfl, by linarith, by linarith⟩

/-- C-edge half-space boundary chart `2 X K + τ K²` for `K = k_H H + k_Q Q + k_S S` (`DROP-UNION` §2 lines 110–118). -/
def cEdgeHalfChart (p : PrefixParams) (τ kH kQ kS : ℝ) : ℝ[X] :=
  let K := C kH * H_drop p + C kQ * Q_poly + C kS * S_poly
  C 2 * (X * K) + C τ * (K ^ 2)

/-- `DROP-UNION` §2 lines 114–119: C-edge half-space boundary & transversality properties. -/
theorem cEdgeHalfChart_boundary_and_transversality (p : PrefixParams)
    {kH : ℝ} (hkH : 0 < kH) (kQ kS : ℝ) :
    (cEdgeHalfChart p 0 kH kQ kS).coeff 16 = 0 ∧
    (cEdgeHalfChart p 0 kH kQ kS).coeff 9 = 2 * kH ∧
    0 < 2 * kH ∧
    ((C kH * H_drop p + C kQ * Q_poly + C kS * S_poly) ^ 2).coeff 16 = kH ^ 2 ∧
    0 < kH ^ 2 ∧
    (∀ kH' kQ' kS' : ℝ,
      cEdgeHalfChart p 0 kH' kQ' kS' - cEdgeHalfChart p 0 kH kQ kS ∈ V_sub p →
      kH' = kH ∧ kQ' = kQ ∧ kS' = kS) := by
  have h0_exp : cEdgeHalfChart p 0 kH kQ kS =
      C (2 * kH) * X ^ 9 + C (2 * kH * p.h) * X ^ 7 + C (2 * kH * p.B) * X ^ 6 +
      C (2 * kQ) * X ^ 5 + C (2 * kH * p.chi) * X ^ 4 + C (2 * kS) * X ^ 3 := by
    unfold cEdgeHalfChart H_drop Q_poly S_poly
    simp only [map_mul, map_zero, map_ofNat]; ring
  have hK2_16 : ((C kH * H_drop p + C kQ * Q_poly + C kS * S_poly) ^ 2).coeff 16 = kH ^ 2 := by
    let R4 := C kQ * Q_poly + C kS * S_poly
    have hR4 : HasCap 4 R4 := hasCap_add (hasCap_C_mul _ hasCap_Q) (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_S))
    have hsp : (C kH * H_drop p + C kQ * Q_poly + C kS * S_poly) ^ 2 =
        (C kH * H_drop p) * (C kH * H_drop p) + (C (2 * kH) * H_drop p * R4 + R4 * R4) := by
      dsimp only [R4]; simp only [map_mul, map_ofNat]; ring
    have hlow12 : HasCap 12 (C (2 * kH) * H_drop p * R4 + R4 * R4) :=
      hasCap_add (hasCap_mul (hasCap_C_mul _ (hasCap_H p)) hR4)
        (hasCap_mono (by decide) (hasCap_mul hR4 hR4))
    rw [hsp, Polynomial.coeff_add, hlow12 16 (by decide), add_zero]
    change ((C kH * H_drop p) * (C kH * H_drop p)).coeff (8 + 8) = kH ^ 2
    rw [coeff_top_mul (hasCap_C_mul _ (hasCap_H p)) (hasCap_C_mul _ (hasCap_H p)),
      Polynomial.coeff_C_mul, coeff_H_8]; ring
  refine ⟨?_, ?_, by linarith, hK2_16, sq_pos_of_pos hkH, ?_⟩
  · rw [h0_exp]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
  · rw [h0_exp]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
  · intro kH' kQ' kS' hdiff
    have hlin : cEdgeHalfChart p 0 kH' kQ' kS' - cEdgeHalfChart p 0 kH kQ kS =
        (2 : ℝ) • (X * (C (kH' - kH) * H_drop p + C (kQ' - kQ) * Q_poly + C (kS' - kS) * S_poly)) := by
      unfold cEdgeHalfChart; rw [poly_smul]; simp only [map_sub, map_zero]; ring
    rw [hlin] at hdiff
    have hmem2 := Submodule.smul_mem (V_sub p) (1 / 2 : ℝ) hdiff
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hmem2
    obtain ⟨h1, h2, h3⟩ := cEdge_X_mul_complement_injective p hmem2
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A-edge half-space boundary chart `2 X K + τ K²` for `K = k_T T + k_H H + k_Q Q + k_S S` (`DROP-FLAG` §4 eq. (5)). -/
def aEdgeHalfChart (p : PrefixParams) (τ kT kH kQ kS : ℝ) : ℝ[X] :=
  let K := C kT * T_drop p + C kH * H_drop p + C kQ * Q_poly + C kS * S_poly
  C 2 * (X * K) + C τ * (K ^ 2)

/-- `DROP-FLAG` §4 eq. (5) & lines 303–307: A-edge half-space boundary & transversality properties. -/
theorem aEdgeHalfChart_boundary_and_transversality (p : PrefixParams)
    {kT : ℝ} (hkT : kT ≠ 0) (kH kQ kS : ℝ) :
    (aEdgeHalfChart p 0 kT kH kQ kS).coeff 24 = 0 ∧
    (aEdgeHalfChart p 0 kT kH kQ kS).coeff 13 = 2 * kT ∧
    2 * kT ≠ 0 ∧
    ((C kT * T_drop p + C kH * H_drop p + C kQ * Q_poly + C kS * S_poly) ^ 2).coeff 24 = kT ^ 2 ∧
    0 < kT ^ 2 := by
  let R8 := C kH * H_drop p + C kQ * Q_poly + C kS * S_poly
  have hR8 : HasCap 8 R8 :=
    hasCap_add (hasCap_add (hasCap_C_mul _ (hasCap_H p)) (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_Q)))
      (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_S))
  have hK : HasCap 12 (C kT * T_drop p + R8) :=
    hasCap_add (hasCap_C_mul _ (hasCap_T p)) (hasCap_mono (by decide) hR8)
  have h0_cap13 : HasCap 13 (aEdgeHalfChart p 0 kT kH kQ kS) := by
    have h0 : aEdgeHalfChart p 0 kT kH kQ kS = C 2 * (X * (C kT * T_drop p + R8)) := by
      unfold aEdgeHalfChart; dsimp only [R8]; simp only [map_zero, zero_mul, add_zero]; ring
    rw [h0]
    exact hasCap_C_mul _ (hasCap_mul hasCap_X hK)
  have h13 : (aEdgeHalfChart p 0 kT kH kQ kS).coeff 13 = 2 * kT := by
    have hsp : aEdgeHalfChart p 0 kT kH kQ kS =
        (C (2 * kT) * X) * T_drop p + C 2 * (X * R8) := by
      unfold aEdgeHalfChart; dsimp only [R8]; simp only [map_mul, map_zero, map_ofNat]; ring
    have hlow9 : HasCap 9 (C 2 * (X * R8)) := hasCap_C_mul _ (hasCap_mul hasCap_X hR8)
    rw [hsp, Polynomial.coeff_add, hlow9 13 (by decide), add_zero]
    change ((C (2 * kT) * X) * T_drop p).coeff (1 + 12) = 2 * kT
    rw [coeff_top_mul (hasCap_C_mul _ hasCap_X) (hasCap_T p), Polynomial.coeff_C_mul,
      Polynomial.coeff_X, coeff_T_12]; norm_num
  have hK2_24 : ((C kT * T_drop p + C kH * H_drop p + C kQ * Q_poly + C kS * S_poly) ^ 2).coeff 24 = kT ^ 2 := by
    have hsp : (C kT * T_drop p + C kH * H_drop p + C kQ * Q_poly + C kS * S_poly) ^ 2 =
        (C kT * T_drop p) * (C kT * T_drop p) + (C (2 * kT) * T_drop p * R8 + R8 * R8) := by
      dsimp only [R8]; simp only [map_mul, map_ofNat]; ring
    have hlow20 : HasCap 20 (C (2 * kT) * T_drop p * R8 + R8 * R8) :=
      hasCap_add (hasCap_mul (hasCap_C_mul _ (hasCap_T p)) hR8)
        (hasCap_mono (by decide) (hasCap_mul hR8 hR8))
    rw [hsp, Polynomial.coeff_add, hlow20 24 (by decide), add_zero]
    change ((C kT * T_drop p) * (C kT * T_drop p)).coeff (12 + 12) = kT ^ 2
    rw [coeff_top_mul (hasCap_C_mul _ (hasCap_T p)) (hasCap_C_mul _ (hasCap_T p)),
      Polynomial.coeff_C_mul, coeff_T_12]; ring
  exact ⟨h0_cap13 24 (by decide), h13, mul_ne_zero two_ne_zero hkT, hK2_24, sq_pos_of_ne_zero hkT⟩

/-- `DROP-UNION` §2 lines 124–127 (C-branch `w` shift recovery at rows `28, 26, 25`). -/
theorem cEdge_shift_w_recovery (p : PrefixParams) {P : ℝ[X]}
    (hP_cap : HasCap 24 P) (hP24 : P.coeff 24 = 1) (hP23 : P.coeff 23 = 0)
    {u : ℝ[X]} (hu_cap : HasCap 12 u) (wQ wS wX : ℝ) :
    let w := eplusPoly wQ wS wX
    let Z_sub := P * w + u * (H_drop p + w)
    Z_sub.coeff 28 = wQ ∧
    Z_sub.coeff 26 = wS + P.coeff 22 * wQ ∧
    Z_sub.coeff 25 = wX + P.coeff 21 * wQ := by
  intro w Z_sub
  have hw_cap : HasCap 4 w := hasCap_eplus wQ wS wX
  have huH_cap : HasCap 20 (u * (H_drop p + w)) :=
    hasCap_mul hu_cap (hasCap_add (hasCap_H p) (hasCap_mono (by decide) hw_cap))
  let P_top := X ^ 24 + C (P.coeff 22) * X ^ 22 + C (P.coeff 21) * X ^ 21
  have hP_top_cap : HasCap 24 P_top :=
    hasCap_add (hasCap_add (hasCap_X_pow 24) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 22))))
      (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 21)))
  let P_low := P - P_top
  have hP_low_cap : HasCap 20 P_low := by
    intro k hk
    by_cases hk24 : 24 < k
    · dsimp only [P_low]
      rw [Polynomial.coeff_sub, hP_cap k hk24, hP_top_cap k hk24, sub_self]
    · have hkle : k ≤ 24 := Nat.le_of_not_lt hk24
      dsimp only [P_low, P_top]
      interval_cases k
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]; norm_num
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]; norm_num
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, hP23]; norm_num
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, hP24]; norm_num
  have hZ_split : Z_sub = P_top * w + (P_low * w + u * (H_drop p + w)) := by
    dsimp only [Z_sub, P_low]; ring
  have htail24 : HasCap 24 (P_low * w + u * (H_drop p + w)) :=
    hasCap_add (hasCap_mul hP_low_cap hw_cap) (hasCap_mono (by decide) huH_cap)
  have hhead : P_top * w =
      C wQ * X ^ 28 + C (wS + P.coeff 22 * wQ) * X ^ 26 + C (wX + P.coeff 21 * wQ) * X ^ 25 +
      C (P.coeff 22 * wS) * X ^ 24 + C (P.coeff 22 * wX + P.coeff 21 * wS) * X ^ 23 +
      C (P.coeff 21 * wX) * X ^ 22 := by
    dsimp only [P_top, w]; unfold eplusPoly Q_poly S_poly; simp only [map_add, map_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ_split, Polynomial.coeff_add, htail24 28 (by decide), add_zero, hhead]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
  · rw [hZ_split, Polynomial.coeff_add, htail24 26 (by decide), add_zero, hhead]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
  · rw [hZ_split, Polynomial.coeff_add, htail24 25 (by decide), add_zero, hhead]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num

/-- `DROP-UNION` §2 lines 127–132 (C-branch `u` shift injectivity). -/
theorem cEdge_shift_u_injective (p : PrefixParams) {P : ℝ[X]}
    (hP24 : P.coeff 24 = 1)
    {w : ℝ[X]} (hw : w ∈ EPlus_sub) (hKw : K_drop p w ≠ 0)
    {u : ℝ[X]} (hu : u ∈ VPlus_sub p)
    (hmem : u * (H_drop p + w) ∈ V_sub p ⊔ Submodule.span ℝ ({P} : Set ℝ[X])) :
    u = 0 := by
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨v, hv, p_part, hp_part, hvp⟩
  rw [Submodule.mem_span_singleton] at hp_part
  rcases hp_part with ⟨lam, rfl⟩
  rw [mem_EPlus_iff] at hw
  rcases hw with ⟨wQ, wS, wX, rfl⟩
  rw [mem_VPlus_iff] at hu
  rcases hu with ⟨uT, uH, uQ, uS, uX, rfl⟩
  obtain ⟨hv_cap12, _, _⟩ := mem_V_sub_props p hv
  have hu_cap12 : HasCap 12 (C uT * T_drop p + C uH * H_drop p + eplusPoly uQ uS uX) :=
    hasCap_add (hasCap_add (hasCap_C_mul _ (hasCap_T p)) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
      (hasCap_mono (by decide) (hasCap_eplus uQ uS uX))
  have hHw_cap8 : HasCap 8 (H_drop p + eplusPoly wQ wS wX) :=
    hasCap_add (hasCap_H p) (hasCap_mono (by decide) (hasCap_eplus wQ wS wX))
  have hprod_cap20 : HasCap 20 ((C uT * T_drop p + C uH * H_drop p + eplusPoly uQ uS uX) *
      (H_drop p + eplusPoly wQ wS wX)) :=
    hasCap_mul hu_cap12 hHw_cap8
  have hlam : lam = 0 := by
    have h24 := congrArg (fun R => R.coeff 24) hvp
    rw [Polynomial.coeff_add, poly_coeff_smul, hv_cap12 24 (by decide), hP24, mul_one, zero_add,
      hprod_cap20 24 (by decide)] at h24
    exact h24
  subst hlam
  simp only [zero_smul, add_zero] at hvp
  rw [hvp] at hv
  obtain ⟨hv2_cap12, _, _⟩ := mem_V_sub_props p hv
  have huT : uT = 0 := by
    have h20 := hv2_cap12 20 (by decide)
    let u8 := C uH * H_drop p + eplusPoly uQ uS uX
    have hu8_cap : HasCap 8 u8 :=
      hasCap_add (hasCap_C_mul _ (hasCap_H p)) (hasCap_mono (by decide) (hasCap_eplus uQ uS uX))
    have hsp : (C uT * T_drop p + C uH * H_drop p + eplusPoly uQ uS uX) * (H_drop p + eplusPoly wQ wS wX) =
        (C uT * T_drop p) * H_drop p +
        ((C uT * T_drop p) * eplusPoly wQ wS wX + u8 * (H_drop p + eplusPoly wQ wS wX)) := by
      dsimp only [u8]; ring
    have hlow16 : HasCap 16 ((C uT * T_drop p) * eplusPoly wQ wS wX + u8 * (H_drop p + eplusPoly wQ wS wX)) :=
      hasCap_add (hasCap_mul (hasCap_C_mul _ (hasCap_T p)) (hasCap_eplus wQ wS wX))
        (hasCap_mul hu8_cap hHw_cap8)
    rw [hsp, Polynomial.coeff_add, hlow16 20 (by decide), add_zero] at h20
    change ((C uT * T_drop p) * H_drop p).coeff (12 + 8) = 0 at h20
    rw [coeff_top_mul (hasCap_C_mul _ (hasCap_T p)) (hasCap_H p), Polynomial.coeff_C_mul,
      coeff_T_12, coeff_H_8] at h20
    linarith
  subst huT
  simp only [map_zero, zero_mul, zero_add] at hv ⊢
  have hT_mem : T_drop p ∈ V_sub p := by rw [← vb5_eq]; exact Submodule.subset_span ⟨5, rfl⟩
  have hMB_u_V2 : M_B_poly p 0 0 (eplusPoly wQ wS wX) * (C uH * H_drop p + eplusPoly uQ uS uX) ∈ V2_sub p := by
    have heq : M_B_poly p 0 0 (eplusPoly wQ wS wX) * (C uH * H_drop p + eplusPoly uQ uS uX) =
        T_drop p * ((C uH * H_drop p + eplusPoly uQ uS uX) * (H_drop p + eplusPoly wQ wS wX)) := by
      unfold M_B_poly; simp only [map_zero, zero_mul, add_zero]; ring
    rw [heq]
    exact Submodule.subset_span ⟨T_drop p, hT_mem, _, hv, rfl⟩
  have h0_E : (0 : ℝ[X]) ∈ EPlus_sub := Submodule.zero_mem _
  have hw_E : eplusPoly wQ wS wX ∈ EPlus_sub := (mem_EPlus_iff (eplusPoly wQ wS wX)).mpr ⟨wQ, wS, wX, rfl⟩
  have hu_V8P : C uH * H_drop p + eplusPoly uQ uS uX ∈ V8Plus_sub p :=
    (mem_V8Plus_iff p _).mpr ⟨uH, uQ, uS, uX, rfl⟩
  exact B_mul_mod_V2_injective p h0_E hw_E hKw hu_V8P hMB_u_V2

end
end MultiplicationBudget.DropUnion
