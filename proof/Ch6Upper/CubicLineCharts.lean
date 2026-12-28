module

public import Ch6Upper.Eight55HModel

/-!
# Cubic-Line Charts `(6, 32, 31)`, `(7, 44, 43)`, `(8, 56, 55)` (`CUBIC-LINE.md`)

Defines the three centered monic real polynomial charts at `X^r + X^3` for
`(m, r, dim) ∈ {(6, 32, 31), (7, 44, 43), (8, 56, 55)}`, proves:
1. Unconditional 6-product computability of `cubic6Poly z`, and 7- and 8-product computability
   of `cubic7Poly z` / `cubic8Poly z` whenever `0 < z 23` (`κ > 0`).
2. Exact monicity, degree `r`, and centered (`coeff (r - 1) = 0`) identities.
3. Exact algebraic projection identities Eq. (5) (`8 → 7`) and Eq. (6) (`7 → 6`).
4. `AnalyticAt ℝ` for `cubic6Map`, `cubic7Map`, `cubic8Map`.
5. `B224` ball evaluators and exact Jacobian column evaluators with soundness proofs.
-/

@[expose] public section

namespace Ch6Upper.CubicLine

open Polynomial MultiplicationBudget Ch6Upper.Dyadic224 Ch6Upper.Eight55

/-! ### 1. Common Base & Polar Pair Polynomials -/

noncomputable def cL {n : ℕ} (z : VecN n) (h0 : 0 < n) (h1 : 1 < n) : ℝ[X] :=
  X ^ 4 + C (z ⟨0, h0⟩) * X ^ 2 + C (z ⟨1, h1⟩) * X

noncomputable def cH {n : ℕ} (z : VecN n) (h7 : 7 < n) : ℝ[X] :=
  X ^ 8 +
    C (z ⟨2, by omega⟩) * X ^ 6 + C (z ⟨3, by omega⟩) * X ^ 5 +
    C (z ⟨4, by omega⟩) * X ^ 4 + C (z ⟨5, by omega⟩) * X ^ 3 +
    C (z ⟨6, by omega⟩) * X ^ 2 + C (z ⟨7, by omega⟩) * X

noncomputable def cT {n : ℕ} (z : VecN n) (h7 : 7 < n) : ℝ[X] :=
  cH z h7 * cL z (by omega) (by omega)

noncomputable def cM {n : ℕ} (z : VecN n) (h11 : 11 < n) : ℝ[X] :=
  cT z (by omega) +
    C (z ⟨8, by omega⟩) * cH z (by omega) +
    C (z ⟨9, by omega⟩) * X ^ 4 + C (z ⟨10, by omega⟩) * X ^ 2 + C (z ⟨11, by omega⟩) * X

noncomputable def cR {n : ℕ} (z : VecN n) (h14 : 14 < n) : ℝ[X] :=
  cH z (by omega) +
    C (z ⟨12, by omega⟩) * X ^ 4 + C (z ⟨13, by omega⟩) * X ^ 2 + C (z ⟨14, by omega⟩) * X

noncomputable def cN {n : ℕ} (z : VecN n) (h18 : 18 < n) : ℝ[X] :=
  C (z ⟨15, by omega⟩) * cH z (by omega) +
    C (z ⟨16, by omega⟩) * X ^ 4 + C (z ⟨17, by omega⟩) * X ^ 2 + C (z ⟨18, by omega⟩) * X

noncomputable def cK {n : ℕ} (z : VecN n) (h22 : 22 < n) : ℝ[X] :=
  C (z ⟨19, by omega⟩) * cH z (by omega) +
    C (z ⟨20, by omega⟩) * X ^ 4 + C (z ⟨21, by omega⟩) * X ^ 2 + C (z ⟨22, by omega⟩) * X

noncomputable def cA {n : ℕ} (z : VecN n) (h23 : 23 < n) : ℝ[X] :=
  cM z (by omega) ^ 2 - cN z (by omega) ^ 2 +
    C (z ⟨23, h23⟩) * (cR z (by omega) ^ 2 - cK z (by omega) ^ 2)

noncomputable def cB {n : ℕ} (z : VecN n) (h22 : 22 < n) : ℝ[X] :=
  cM z (by omega) * cR z (by omega) - cN z (by omega) * cK z (by omega)

/-! ### 2. The Three Charts `(6, 32, 31)`, `(7, 44, 43)`, `(8, 56, 55)` -/

noncomputable def cubic6Poly (z : VecN 31) : ℝ[X] :=
  let H := cH z (by omega)
  let T := cT z (by omega)
  let M := cM z (by omega)
  let R := cR z (by omega)
  let N := cN z (by omega)
  let P := (M + N) * (M - N)
  let F := P + C (z 20) * T + C (z 21) * H + C (z 22) * X ^ 4 + C (z 23) * X ^ 2 + C (z 24) * X
  let G := R + C (z 19)
  F * G + C (z 25) * T + C (z 26) * H + C (z 27) * X ^ 4 + C (z 28) * X ^ 2 + C (z 29) * X + C (z 30)

noncomputable def cubic6Map (z : VecN 31) : VecN 31 :=
  fun i => (cubic6Poly z - X ^ 3).coeff i.val

noncomputable def cubic7Poly (z : VecN 43) : ℝ[X] :=
  let H := cH z (by omega)
  let T := cT z (by omega)
  let A := cA z (by omega)
  let B := cB z (by omega)
  let F := A + C (z 24) * B + C (z 25) * T + C (z 26) * H + C (z 27) * X ^ 4 +
    C (z 28) * X ^ 2 + C (z 29) * X + C (z 30)
  let G := B + C (z 31) * T + C (z 32) * H + C (z 33) * X ^ 4 +
    C (z 34) * X ^ 2 + C (z 35) * X + C (z 36)
  F * G + C (z 37) * T + C (z 38) * H + C (z 39) * X ^ 4 +
    C (z 40) * X ^ 2 + C (z 41) * X + C (z 42)

noncomputable def cubic7Map (z : VecN 43) : VecN 43 :=
  fun i => (cubic7Poly z - X ^ 3).coeff i.val

noncomputable def cubic8Poly (z : VecN 55) : ℝ[X] :=
  let H := cH z (by omega)
  let T := cT z (by omega)
  let A := cA z (by omega)
  let B := cB z (by omega)
  let F0 := A + C (z 24) * X + C (z 25) * X ^ 2 + C (z 26) * X ^ 4 +
    C (z 27) * H + C (z 28) * T + C (z 29) * B
  let G0 := B + C (z 30) * X + C (z 31) * X ^ 2 + C (z 32) * X ^ 4 +
    C (z 33) * H + C (z 34) * T
  let Z := F0 * G0
  let P0 := Z + C (z 35) * X + C (z 36) * X ^ 2 + C (z 37) * X ^ 4 +
    C (z 38) * H + C (z 39) * T + C (z 40) * B + C (z 41) * A
  let Q0 := T + C (z 42) * X + C (z 43) * X ^ 2 + C (z 44) * X ^ 4 + C (z 45) * H
  P0 * Q0 + C (z 46) * X + C (z 47) * X ^ 2 + C (z 48) * X ^ 4 +
    C (z 49) * H + C (z 50) * T + C (z 51) * B + C (z 52) * A + C (z 53) * Z + C (z 54)

noncomputable def cubic8Map (z : VecN 55) : VecN 55 :=
  fun i => (cubic8Poly z - X ^ 3).coeff i.val

/-! ### 3. Unconditional Degree-8 `cH` Realization & `Computes` Proofs -/

/-- Any `X^8 + h6 X^6 + h5 X^5 + h4 X^4 + h3 X^3 + h2 X^2 + h1 X` is realized by a single
real product `(X^4 + a X^2 + b X)(X^4 + c X^2 + d X)` plus a linear combination of `X^4, X^2, X`. -/
lemma cH_real_factorization (h6 h5 h4 h3 h2 h1 : ℝ) :
    ∃ a b c d e4 e2 e1 : ℝ,
      X ^ 8 + C h6 * X ^ 6 + C h5 * X ^ 5 + C h4 * X ^ 4 + C h3 * X ^ 3 + C h2 * X ^ 2 + C h1 * X =
        (X ^ 4 + C a * X ^ 2 + C b * X) * (X ^ 4 + C c * X ^ 2 + C d * X) +
        C e4 * X ^ 4 + C e2 * X ^ 2 + C e1 * X := by
  let a : ℝ := (h6 + 1) / 2
  let c : ℝ := (h6 - 1) / 2
  let d : ℝ := h3 - c * h5
  let b : ℝ := a * h5 - h3
  refine ⟨a, b, c, d, h4 - a * c, h2 - b * d, h1, ?_⟩
  have h1' : a + c = h6 := by dsimp [a, c]; ring
  have h2' : b + d = h5 := by dsimp [a, c, b, d]; ring
  have h3' : a * d + b * c = h3 := by dsimp [a, c, b, d]; ring
  have h4' : a * c + (h4 - a * c) = h4 := by ring
  have h5' : b * d + (h2 - b * d) = h2 := by ring
  have hexp : (X ^ 4 + C a * X ^ 2 + C b * X) * (X ^ 4 + C c * X ^ 2 + C d * X) +
      C (h4 - a * c) * X ^ 4 + C (h2 - b * d) * X ^ 2 + C h1 * X =
      X ^ 8 + C (a + c) * X ^ 6 + C (b + d) * X ^ 5 + C (a * c + (h4 - a * c)) * X ^ 4 +
      C (a * d + b * c) * X ^ 3 + C (b * d + (h2 - b * d)) * X ^ 2 + C h1 * X := by
    simp only [map_add, map_sub, map_mul]
    ring
  rw [hexp, h1', h2', h3', h4', h5']

private lemma cmul_mem (V : Space ℝ) (c : ℝ) {p : ℝ[X]} (hp : p ∈ V) : C c * p ∈ V := by
  rw [← Polynomial.smul_eq_C_mul]; exact V.smul_mem c hp

private lemma cconst_mem (V : Space ℝ) (h1 : (1 : ℝ[X]) ∈ V) (c : ℝ) : C c ∈ V := by
  simpa [mul_one] using cmul_mem V c h1

/-- Common 4-multiplication prefix: from `inputs ℝ`, 4 multiplications yield a subspace `V4`
containing `1, X, X^2, X^4, cH, cT`. -/
private lemma base_four_gates {n : ℕ} (z : VecN n) (h7 : 7 < n) :
    ∃ (V4 : Space ℝ),
      (∀ (m : ℕ) (p : ℝ[X]), Computes V4 m p → Computes (inputs ℝ) (m + 4) p) ∧
      (1 : ℝ[X]) ∈ V4 ∧ (X : ℝ[X]) ∈ V4 ∧ (X : ℝ[X]) ^ 2 ∈ V4 ∧
      (X : ℝ[X]) ^ 4 ∈ V4 ∧ cH z h7 ∈ V4 ∧ cT z h7 ∈ V4 := by
  obtain ⟨a, b, c, d, e4, e2, e1, hH⟩ :=
    cH_real_factorization (z ⟨2, by omega⟩) (z ⟨3, by omega⟩) (z ⟨4, by omega⟩)
      (z ⟨5, by omega⟩) (z ⟨6, by omega⟩) (z ⟨7, by omega⟩)
  set V0 : Space ℝ := inputs ℝ
  have h1_0 : (1 : ℝ[X]) ∈ V0 := Submodule.subset_span (by simp)
  have hX_0 : (X : ℝ[X]) ∈ V0 := Submodule.subset_span (by simp)
  set V1 : Space ℝ := V0 ⊔ Submodule.span ℝ {(X : ℝ[X]) ^ 2}
  have h1_1 : (1 : ℝ[X]) ∈ V1 := Submodule.mem_sup_left h1_0
  have hX_1 : (X : ℝ[X]) ∈ V1 := Submodule.mem_sup_left hX_0
  have hX2_1 : (X : ℝ[X]) ^ 2 ∈ V1 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  set V2 : Space ℝ := V1 ⊔ Submodule.span ℝ {(X : ℝ[X]) ^ 4}
  have h1_2 : (1 : ℝ[X]) ∈ V2 := Submodule.mem_sup_left h1_1
  have hX_2 : (X : ℝ[X]) ∈ V2 := Submodule.mem_sup_left hX_1
  have hX2_2 : (X : ℝ[X]) ^ 2 ∈ V2 := Submodule.mem_sup_left hX2_1
  have hX4_2 : (X : ℝ[X]) ^ 4 ∈ V2 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  set f1 : ℝ[X] := X ^ 4 + C a * X ^ 2 + C b * X
  set f2 : ℝ[X] := X ^ 4 + C c * X ^ 2 + C d * X
  have hf1_2 : f1 ∈ V2 := V2.add_mem (V2.add_mem hX4_2 (cmul_mem V2 a hX2_2)) (cmul_mem V2 b hX_2)
  have hf2_2 : f2 ∈ V2 := V2.add_mem (V2.add_mem hX4_2 (cmul_mem V2 c hX2_2)) (cmul_mem V2 d hX_2)
  set H0 : ℝ[X] := f1 * f2
  set V3 : Space ℝ := V2 ⊔ Submodule.span ℝ {H0}
  have h1_3 : (1 : ℝ[X]) ∈ V3 := Submodule.mem_sup_left h1_2
  have hX_3 : (X : ℝ[X]) ∈ V3 := Submodule.mem_sup_left hX_2
  have hX2_3 : (X : ℝ[X]) ^ 2 ∈ V3 := Submodule.mem_sup_left hX2_2
  have hX4_3 : (X : ℝ[X]) ^ 4 ∈ V3 := Submodule.mem_sup_left hX4_2
  have hH0_3 : H0 ∈ V3 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hH_3 : cH z h7 ∈ V3 := by
    have : cH z h7 = H0 + C e4 * X ^ 4 + C e2 * X ^ 2 + C e1 * X := hH
    rw [this]
    exact V3.add_mem (V3.add_mem (V3.add_mem hH0_3 (cmul_mem V3 e4 hX4_3)) (cmul_mem V3 e2 hX2_3)) (cmul_mem V3 e1 hX_3)
  have hL_3 : cL z (by omega) (by omega) ∈ V3 :=
    V3.add_mem (V3.add_mem hX4_3 (cmul_mem V3 _ hX2_3)) (cmul_mem V3 _ hX_3)
  set V4 : Space ℝ := V3 ⊔ Submodule.span ℝ {cT z h7}
  refine ⟨V4, fun m p hp => ?_,
    Submodule.mem_sup_left h1_3, Submodule.mem_sup_left hX_3, Submodule.mem_sup_left hX2_3,
    Submodule.mem_sup_left hX4_3, Submodule.mem_sup_left hH_3,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩
  have h4 : Computes V3 (m + 1) p :=
    Computes.gate (f := cH z h7) (g := cL z (by omega) (by omega)) hH_3 hL_3 hp
  have h3 : Computes V2 (m + 2) p := Computes.gate (f := f1) (g := f2) hf1_2 hf2_2 h4
  have h2 : Computes V1 (m + 3) p := by
    have hq : (X : ℝ[X]) ^ 2 * (X : ℝ[X]) ^ 2 = X ^ 4 := by ring
    exact Computes.gate (f := X ^ 2) (g := X ^ 2) hX2_1 hX2_1 (by rwa [hq])
  have h1 : Computes V0 (m + 4) p := by
    have hs : (X : ℝ[X]) * (X : ℝ[X]) = X ^ 2 := by ring
    exact Computes.gate (f := X) (g := X) hX_0 hX_0 (by rwa [hs])
  exact h1

/-- Chart 6 is unconditionally computable in 6 multiplications for every `z : VecN 31`. -/
theorem cubic6Poly_computes (z : VecN 31) :
    Computes (inputs ℝ) 6 (cubic6Poly z) := by
  obtain ⟨V4, hstep, h1, hX, hX2, hX4, hH, hT⟩ := base_four_gates z (by omega)
  apply hstep 2
  have hM : cM z (by omega) ∈ V4 :=
    V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem hT (cmul_mem V4 _ hH))
      (cmul_mem V4 _ hX4)) (cmul_mem V4 _ hX2)) (cmul_mem V4 _ hX)
  have hR : cR z (by omega) ∈ V4 :=
    V4.add_mem (V4.add_mem (V4.add_mem hH (cmul_mem V4 _ hX4)) (cmul_mem V4 _ hX2)) (cmul_mem V4 _ hX)
  have hN : cN z (by omega) ∈ V4 :=
    V4.add_mem (V4.add_mem (V4.add_mem (cmul_mem V4 _ hH) (cmul_mem V4 _ hX4))
      (cmul_mem V4 _ hX2)) (cmul_mem V4 _ hX)
  set P := (cM z (by omega) + cN z (by omega)) * (cM z (by omega) - cN z (by omega))
  set V5 : Space ℝ := V4 ⊔ Submodule.span ℝ {P}
  have h1_5 := Submodule.mem_sup_left (T := Submodule.span ℝ {P}) h1
  have hX_5 := Submodule.mem_sup_left (T := Submodule.span ℝ {P}) hX
  have hX2_5 := Submodule.mem_sup_left (T := Submodule.span ℝ {P}) hX2
  have hX4_5 := Submodule.mem_sup_left (T := Submodule.span ℝ {P}) hX4
  have hH_5 := Submodule.mem_sup_left (T := Submodule.span ℝ {P}) hH
  have hT_5 := Submodule.mem_sup_left (T := Submodule.span ℝ {P}) hT
  have hR_5 := Submodule.mem_sup_left (T := Submodule.span ℝ {P}) hR
  have hP_5 : P ∈ V5 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  set F := P + C (z 20) * cT z (by omega) + C (z 21) * cH z (by omega) +
    C (z 22) * X ^ 4 + C (z 23) * X ^ 2 + C (z 24) * X
  set G := cR z (by omega) + C (z 19)
  have hF_5 : F ∈ V5 :=
    V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem hP_5 (cmul_mem V5 _ hT_5))
      (cmul_mem V5 _ hH_5)) (cmul_mem V5 _ hX4_5)) (cmul_mem V5 _ hX2_5)) (cmul_mem V5 _ hX_5)
  have hG_5 : G ∈ V5 := V5.add_mem hR_5 (cconst_mem V5 h1_5 (z 19))
  refine Computes.gate (f := cM z (by omega) + cN z (by omega))
    (g := cM z (by omega) - cN z (by omega)) (V4.add_mem hM hN) (V4.sub_mem hM hN) ?_
  refine Computes.gate (f := F) (g := G) hF_5 hG_5 ?_
  apply Computes.finish
  set V6 : Space ℝ := V5 ⊔ Submodule.span ℝ {F * G}
  have hFG_6 : F * G ∈ V6 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  exact V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem hFG_6
    (cmul_mem V6 _ (Submodule.mem_sup_left hT_5)))
    (cmul_mem V6 _ (Submodule.mem_sup_left hH_5)))
    (cmul_mem V6 _ (Submodule.mem_sup_left hX4_5)))
    (cmul_mem V6 _ (Submodule.mem_sup_left hX2_5)))
    (cmul_mem V6 _ (Submodule.mem_sup_left hX_5)))
    (cconst_mem V6 (Submodule.mem_sup_left h1_5) (z 30))

/-- Polar-pair 6-multiplication prefix: whenever `0 < z 23`, 6 multiplications yield a subspace
`V6` containing `1, X, X^2, X^4, H, T, A, B`. -/
private lemma polar_six_gates {n : ℕ} (z : VecN n) (h23 : 23 < n) (hκ : 0 < z ⟨23, h23⟩) :
    ∃ (V6 : Space ℝ),
      (∀ (m : ℕ) (p : ℝ[X]), Computes V6 m p → Computes (inputs ℝ) (m + 6) p) ∧
      (1 : ℝ[X]) ∈ V6 ∧ (X : ℝ[X]) ∈ V6 ∧ (X : ℝ[X]) ^ 2 ∈ V6 ∧
      (X : ℝ[X]) ^ 4 ∈ V6 ∧ cH z (by omega) ∈ V6 ∧ cT z (by omega) ∈ V6 ∧
      cA z h23 ∈ V6 ∧ cB z (by omega) ∈ V6 := by
  obtain ⟨V4, hstep, h1, hX, hX2, hX4, hH, hT⟩ := base_four_gates z (by omega)
  have hM : cM z (by omega) ∈ V4 :=
    V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem hT (cmul_mem V4 _ hH))
      (cmul_mem V4 _ hX4)) (cmul_mem V4 _ hX2)) (cmul_mem V4 _ hX)
  have hR : cR z (by omega) ∈ V4 :=
    V4.add_mem (V4.add_mem (V4.add_mem hH (cmul_mem V4 _ hX4)) (cmul_mem V4 _ hX2)) (cmul_mem V4 _ hX)
  have hN : cN z (by omega) ∈ V4 :=
    V4.add_mem (V4.add_mem (V4.add_mem (cmul_mem V4 _ hH) (cmul_mem V4 _ hX4))
      (cmul_mem V4 _ hX2)) (cmul_mem V4 _ hX)
  have hK : cK z (by omega) ∈ V4 :=
    V4.add_mem (V4.add_mem (V4.add_mem (cmul_mem V4 _ hH) (cmul_mem V4 _ hX4))
      (cmul_mem V4 _ hX2)) (cmul_mem V4 _ hX)
  let t : ℝ := Real.sqrt (z ⟨23, h23⟩)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hκ
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have ht_sq : t * t = z ⟨23, h23⟩ := Real.mul_self_sqrt (le_of_lt hκ)
  set f1 := cM z (by omega) + cN z (by omega) + C t * (cR z (by omega) + cK z (by omega))
  set g1 := cM z (by omega) - cN z (by omega) + C t * (cR z (by omega) - cK z (by omega))
  set f2 := cM z (by omega) + cN z (by omega) - C t * (cR z (by omega) + cK z (by omega))
  set g2 := cM z (by omega) - cN z (by omega) - C t * (cR z (by omega) - cK z (by omega))
  set Pp := f1 * g1
  set Pm := f2 * g2
  set V5 : Space ℝ := V4 ⊔ Submodule.span ℝ {Pp}
  set V6 : Space ℝ := V5 ⊔ Submodule.span ℝ {Pm}
  have hf1 : f1 ∈ V4 := V4.add_mem (V4.add_mem hM hN) (cmul_mem V4 t (V4.add_mem hR hK))
  have hg1 : g1 ∈ V4 := V4.add_mem (V4.sub_mem hM hN) (cmul_mem V4 t (V4.sub_mem hR hK))
  have hf2 : f2 ∈ V5 := Submodule.mem_sup_left (V4.sub_mem (V4.add_mem hM hN) (cmul_mem V4 t (V4.add_mem hR hK)))
  have hg2 : g2 ∈ V5 := Submodule.mem_sup_left (V4.sub_mem (V4.sub_mem hM hN) (cmul_mem V4 t (V4.sub_mem hR hK)))
  have hPp_6 : Pp ∈ V6 := Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hPm_6 : Pm ∈ V6 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hA_eq : cA z h23 = C (1 / 2 : ℝ) * (Pp + Pm) := by
    unfold cA
    have hCt : C t * C t = C (z ⟨23, h23⟩) := by rw [← C_mul, ht_sq]
    have h2 : C (1 / 2 : ℝ) * (2 : ℝ[X]) = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
    rw [← hCt]
    dsimp only [Pp, Pm, f1, g1, f2, g2]
    linear_combination -(cM z (by omega) ^ 2 - cN z (by omega) ^ 2 +
      C t * C t * (cR z (by omega) ^ 2 - cK z (by omega) ^ 2)) * h2
  have hB_eq : cB z (by omega) = C (1 / (4 * t) : ℝ) * (Pp - Pm) := by
    unfold cB
    have h4t : C (1 / (4 * t) : ℝ) * (4 * C t) = 1 := by
      rw [← C_ofNat, ← C_mul, ← C_mul]
      have : 1 / (4 * t) * (4 * t) = 1 := by field_simp [ht_ne]
      rw [this, C_1]
    dsimp only [Pp, Pm, f1, g1, f2, g2]
    linear_combination -(cM z (by omega) * cR z (by omega) - cN z (by omega) * cK z (by omega)) * h4t
  refine ⟨V6, fun m p hp => ?_,
    Submodule.mem_sup_left (Submodule.mem_sup_left h1),
    Submodule.mem_sup_left (Submodule.mem_sup_left hX),
    Submodule.mem_sup_left (Submodule.mem_sup_left hX2),
    Submodule.mem_sup_left (Submodule.mem_sup_left hX4),
    Submodule.mem_sup_left (Submodule.mem_sup_left hH),
    Submodule.mem_sup_left (Submodule.mem_sup_left hT),
    by rw [hA_eq]; exact cmul_mem V6 _ (V6.add_mem hPp_6 hPm_6),
    by rw [hB_eq]; exact cmul_mem V6 _ (V6.sub_mem hPp_6 hPm_6)⟩
  have h6 : Computes V4 (m + 2) p :=
    Computes.gate (f := f1) (g := g1) hf1 hg1 (Computes.gate (f := f2) (g := g2) hf2 hg2 hp)
  have := hstep (m + 2) p h6
  simpa [Nat.add_assoc] using this

/-- Chart 7 is computable in 7 multiplications whenever `0 < z 23`. -/
theorem cubic7Poly_computes (z : VecN 43) (hκ : 0 < z 23) :
    Computes (inputs ℝ) 7 (cubic7Poly z) := by
  obtain ⟨V6, hstep, h1, hX, hX2, hX4, hH, hT, hA, hB⟩ := polar_six_gates z (by omega) hκ
  apply hstep 1
  set F := cA z (by omega) + C (z 24) * cB z (by omega) + C (z 25) * cT z (by omega) +
    C (z 26) * cH z (by omega) + C (z 27) * X ^ 4 + C (z 28) * X ^ 2 + C (z 29) * X + C (z 30)
  set G := cB z (by omega) + C (z 31) * cT z (by omega) + C (z 32) * cH z (by omega) +
    C (z 33) * X ^ 4 + C (z 34) * X ^ 2 + C (z 35) * X + C (z 36)
  have hF : F ∈ V6 :=
    V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem hA
      (cmul_mem V6 _ hB)) (cmul_mem V6 _ hT)) (cmul_mem V6 _ hH)) (cmul_mem V6 _ hX4))
      (cmul_mem V6 _ hX2)) (cmul_mem V6 _ hX)) (cconst_mem V6 h1 (z 30))
  have hG : G ∈ V6 :=
    V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem hB
      (cmul_mem V6 _ hT)) (cmul_mem V6 _ hH)) (cmul_mem V6 _ hX4))
      (cmul_mem V6 _ hX2)) (cmul_mem V6 _ hX)) (cconst_mem V6 h1 (z 36))
  refine Computes.gate (f := F) (g := G) hF hG ?_
  apply Computes.finish
  set V7 : Space ℝ := V6 ⊔ Submodule.span ℝ {F * G}
  have hFG : F * G ∈ V7 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  exact V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem hFG
    (cmul_mem V7 _ (Submodule.mem_sup_left hT)))
    (cmul_mem V7 _ (Submodule.mem_sup_left hH)))
    (cmul_mem V7 _ (Submodule.mem_sup_left hX4)))
    (cmul_mem V7 _ (Submodule.mem_sup_left hX2)))
    (cmul_mem V7 _ (Submodule.mem_sup_left hX)))
    (cconst_mem V7 (Submodule.mem_sup_left h1) (z 42))

/-- Chart 8 is computable in 8 multiplications whenever `0 < z 23`. -/
theorem cubic8Poly_computes (z : VecN 55) (hκ : 0 < z 23) :
    Computes (inputs ℝ) 8 (cubic8Poly z) := by
  obtain ⟨V6, hstep, h1, hX, hX2, hX4, hH, hT, hA, hB⟩ := polar_six_gates z (by omega) hκ
  apply hstep 2
  set F0 := cA z (by omega) + C (z 24) * X + C (z 25) * X ^ 2 + C (z 26) * X ^ 4 +
    C (z 27) * cH z (by omega) + C (z 28) * cT z (by omega) + C (z 29) * cB z (by omega)
  set G0 := cB z (by omega) + C (z 30) * X + C (z 31) * X ^ 2 + C (z 32) * X ^ 4 +
    C (z 33) * cH z (by omega) + C (z 34) * cT z (by omega)
  have hF0 : F0 ∈ V6 :=
    V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem hA
      (cmul_mem V6 _ hX)) (cmul_mem V6 _ hX2)) (cmul_mem V6 _ hX4))
      (cmul_mem V6 _ hH)) (cmul_mem V6 _ hT)) (cmul_mem V6 _ hB)
  have hG0 : G0 ∈ V6 :=
    V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem hB
      (cmul_mem V6 _ hX)) (cmul_mem V6 _ hX2)) (cmul_mem V6 _ hX4))
      (cmul_mem V6 _ hH)) (cmul_mem V6 _ hT)
  refine Computes.gate (f := F0) (g := G0) hF0 hG0 ?_
  set Z := F0 * G0
  set V7 : Space ℝ := V6 ⊔ Submodule.span ℝ {Z}
  have hZ : Z ∈ V7 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  set P0 := Z + C (z 35) * X + C (z 36) * X ^ 2 + C (z 37) * X ^ 4 +
    C (z 38) * cH z (by omega) + C (z 39) * cT z (by omega) +
    C (z 40) * cB z (by omega) + C (z 41) * cA z (by omega)
  set Q0 := cT z (by omega) + C (z 42) * X + C (z 43) * X ^ 2 + C (z 44) * X ^ 4 +
    C (z 45) * cH z (by omega)
  have hP0 : P0 ∈ V7 :=
    V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem hZ
      (cmul_mem V7 _ (Submodule.mem_sup_left hX)))
      (cmul_mem V7 _ (Submodule.mem_sup_left hX2)))
      (cmul_mem V7 _ (Submodule.mem_sup_left hX4)))
      (cmul_mem V7 _ (Submodule.mem_sup_left hH)))
      (cmul_mem V7 _ (Submodule.mem_sup_left hT)))
      (cmul_mem V7 _ (Submodule.mem_sup_left hB)))
      (cmul_mem V7 _ (Submodule.mem_sup_left hA))
  have hQ0 : Q0 ∈ V7 :=
    V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (Submodule.mem_sup_left hT)
      (cmul_mem V7 _ (Submodule.mem_sup_left hX)))
      (cmul_mem V7 _ (Submodule.mem_sup_left hX2)))
      (cmul_mem V7 _ (Submodule.mem_sup_left hX4)))
      (cmul_mem V7 _ (Submodule.mem_sup_left hH))
  refine Computes.gate (f := P0) (g := Q0) hP0 hQ0 ?_
  apply Computes.finish
  set V8 : Space ℝ := V7 ⊔ Submodule.span ℝ {P0 * Q0}
  have hPQ : P0 * Q0 ∈ V8 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  exact V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem hPQ
    (cmul_mem V8 _ (Submodule.mem_sup_left (Submodule.mem_sup_left hX))))
    (cmul_mem V8 _ (Submodule.mem_sup_left (Submodule.mem_sup_left hX2))))
    (cmul_mem V8 _ (Submodule.mem_sup_left (Submodule.mem_sup_left hX4))))
    (cmul_mem V8 _ (Submodule.mem_sup_left (Submodule.mem_sup_left hH))))
    (cmul_mem V8 _ (Submodule.mem_sup_left (Submodule.mem_sup_left hT))))
    (cmul_mem V8 _ (Submodule.mem_sup_left (Submodule.mem_sup_left hB))))
    (cmul_mem V8 _ (Submodule.mem_sup_left (Submodule.mem_sup_left hA))))
    (cmul_mem V8 _ (Submodule.mem_sup_left hZ)))
    (cconst_mem V8 (Submodule.mem_sup_left (Submodule.mem_sup_left h1)) (z 54))

/-! ### 4. Exact Monicity, Degree & Centered Identities -/

private lemma coeff_gt_of_natDegree_le {p : ℝ[X]} {d n : ℕ} (h : p.natDegree ≤ d) (hn : d < n) :
    p.coeff n = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hn)

private lemma natDegree_C_mul_le (c : ℝ) (p : ℝ[X]) (d : ℕ) (h : p.natDegree ≤ d) :
    (C c * p).natDegree ≤ d :=
  le_trans (Polynomial.natDegree_C_mul_le c p) h

private lemma natDegree_cL_le {n : ℕ} (z : VecN n) (h0 : 0 < n) (h1 : 1 < n) :
    (cL z h0 h1).natDegree ≤ 4 := by
  unfold cL; compute_degree!

private lemma coeff_cL_4 {n : ℕ} (z : VecN n) (h0 : 0 < n) (h1 : 1 < n) :
    (cL z h0 h1).coeff 4 = 1 := by
  unfold cL; simp [coeff_X_pow]

private lemma coeff_cL_3 {n : ℕ} (z : VecN n) (h0 : 0 < n) (h1 : 1 < n) :
    (cL z h0 h1).coeff 3 = 0 := by
  unfold cL; simp [coeff_X_pow]

private lemma natDegree_cH_le {n : ℕ} (z : VecN n) (h7 : 7 < n) :
    (cH z h7).natDegree ≤ 8 := by
  unfold cH; compute_degree!

private lemma coeff_cH_8 {n : ℕ} (z : VecN n) (h7 : 7 < n) :
    (cH z h7).coeff 8 = 1 := by
  unfold cH; simp [coeff_X_pow]

private lemma coeff_cH_7 {n : ℕ} (z : VecN n) (h7 : 7 < n) :
    (cH z h7).coeff 7 = 0 := by
  unfold cH; simp [coeff_X_pow]

private lemma coeff_mul_top {p q : ℝ[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rcases lt_or_gt_of_ne (show x.1 ≠ a by intro h1; apply hne; ext; exact h1; omega) with hlt | hgt
    · have : b < x.2 := by omega
      rw [coeff_gt_of_natDegree_le hq this, mul_zero]
    · rw [coeff_gt_of_natDegree_le hp hgt, zero_mul]
  · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr rfl)

private lemma coeff_mul_subtop {p q : ℝ[X]} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b - 1) = p.coeff a * q.coeff (b - 1) + p.coeff (a - 1) * q.coeff b := by
  rw [Polynomial.coeff_mul]
  have hne : (a, b - 1) ≠ (a - 1, b) := by intro h; injection h; omega
  rw [Finset.sum_eq_add (a, b - 1) (a - 1, b) hne]
  · intro ⟨i, j⟩ hij ⟨h1, h2⟩
    rw [Finset.mem_antidiagonal] at hij
    by_cases hi : a < i
    · rw [coeff_gt_of_natDegree_le hp hi, zero_mul]
    · have hj : b < j := by
        by_contra hle; push Not at hle
        have : (i = a ∧ j = b - 1) ∨ (i = a - 1 ∧ j = b) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1 rfl
        · exact h2 rfl
      rw [coeff_gt_of_natDegree_le hq hj, mul_zero]
  · intro h; exfalso; apply h; rw [Finset.mem_antidiagonal]; omega
  · intro h; exfalso; apply h; rw [Finset.mem_antidiagonal]; omega

private lemma natDegree_cT_le {n : ℕ} (z : VecN n) (h7 : 7 < n) :
    (cT z h7).natDegree ≤ 12 :=
  le_trans Polynomial.natDegree_mul_le (add_le_add (natDegree_cH_le z h7) (natDegree_cL_le z (by omega) (by omega)))

private lemma coeff_cT_12 {n : ℕ} (z : VecN n) (h7 : 7 < n) : (cT z h7).coeff 12 = 1 := by
  unfold cT; rw [show (12 : ℕ) = 8 + 4 from rfl, coeff_mul_top (natDegree_cH_le z h7) (natDegree_cL_le z (by omega) (by omega))]
  rw [coeff_cH_8, coeff_cL_4, one_mul]

private lemma coeff_cT_11 {n : ℕ} (z : VecN n) (h7 : 7 < n) : (cT z h7).coeff 11 = 0 := by
  unfold cT
  rw [show (11 : ℕ) = 8 + 4 - 1 from rfl,
    coeff_mul_subtop (by omega) (by omega) (natDegree_cH_le z h7) (natDegree_cL_le z (by omega) (by omega))]
  rw [coeff_cH_8, coeff_cL_3, coeff_cH_7, coeff_cL_4]; ring

private lemma natDegree_cM_le {n : ℕ} (z : VecN n) (h11 : 11 < n) : (cM z h11).natDegree ≤ 12 := by
  unfold cM
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le (natDegree_cT_le z (by omega))
          (natDegree_C_mul_le _ _ 12 (le_trans (natDegree_cH_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 12 (by compute_degree!)))
      (natDegree_C_mul_le _ _ 12 (by compute_degree!)))
    (natDegree_C_mul_le _ _ 12 (by compute_degree!))

private lemma coeff_cM_12 {n : ℕ} (z : VecN n) (h11 : 11 < n) : (cM z h11).coeff 12 = 1 := by
  unfold cM
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
    coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 12),
    coeff_cT_12]; norm_num

private lemma coeff_cM_11 {n : ℕ} (z : VecN n) (h11 : 11 < n) : (cM z h11).coeff 11 = 0 := by
  unfold cM
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
    coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 11),
    coeff_cT_11]; norm_num

private lemma natDegree_cR_le {n : ℕ} (z : VecN n) (h14 : 14 < n) : (cR z h14).natDegree ≤ 8 := by
  unfold cR
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_cH_le z (by omega))
        (natDegree_C_mul_le _ _ 8 (by compute_degree!)))
      (natDegree_C_mul_le _ _ 8 (by compute_degree!)))
    (natDegree_C_mul_le _ _ 8 (by compute_degree!))

private lemma coeff_cR_8 {n : ℕ} (z : VecN n) (h14 : 14 < n) : (cR z h14).coeff 8 = 1 := by
  unfold cR; simp [coeff_cH_8, coeff_X_pow]

private lemma coeff_cR_7 {n : ℕ} (z : VecN n) (h14 : 14 < n) : (cR z h14).coeff 7 = 0 := by
  unfold cR; simp [coeff_cH_7, coeff_X_pow]

private lemma natDegree_cN_le {n : ℕ} (z : VecN n) (h18 : 18 < n) : (cN z h18).natDegree ≤ 8 := by
  unfold cN
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le
        (natDegree_C_mul_le _ _ 8 (natDegree_cH_le z (by omega)))
        (natDegree_C_mul_le _ _ 8 (by compute_degree!)))
      (natDegree_C_mul_le _ _ 8 (by compute_degree!)))
    (natDegree_C_mul_le _ _ 8 (by compute_degree!))

private lemma natDegree_cK_le {n : ℕ} (z : VecN n) (h22 : 22 < n) : (cK z h22).natDegree ≤ 8 := by
  unfold cK
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le
        (natDegree_C_mul_le _ _ 8 (natDegree_cH_le z (by omega)))
        (natDegree_C_mul_le _ _ 8 (by compute_degree!)))
      (natDegree_C_mul_le _ _ 8 (by compute_degree!)))
    (natDegree_C_mul_le _ _ 8 (by compute_degree!))

private lemma natDegree_cA_le {n : ℕ} (z : VecN n) (h23 : 23 < n) : (cA z h23).natDegree ≤ 24 := by
  unfold cA
  have hM2 : (cM z (by omega) ^ 2).natDegree ≤ 24 := by
    rw [sq]; exact le_trans Polynomial.natDegree_mul_le (add_le_add (natDegree_cM_le z (by omega)) (natDegree_cM_le z (by omega)))
  have hN2 : (cN z (by omega) ^ 2).natDegree ≤ 24 := by
    rw [sq]; exact le_trans Polynomial.natDegree_mul_le (le_trans (add_le_add (natDegree_cN_le z (by omega)) (natDegree_cN_le z (by omega))) (by omega))
  have hR2 : (cR z (by omega) ^ 2).natDegree ≤ 24 := by
    rw [sq]; exact le_trans Polynomial.natDegree_mul_le (le_trans (add_le_add (natDegree_cR_le z (by omega)) (natDegree_cR_le z (by omega))) (by omega))
  have hK2 : (cK z (by omega) ^ 2).natDegree ≤ 24 := by
    rw [sq]; exact le_trans Polynomial.natDegree_mul_le (le_trans (add_le_add (natDegree_cK_le z (by omega)) (natDegree_cK_le z (by omega))) (by omega))
  exact natDegree_add_le_of_degree_le
    (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hM2 hN2))
    (natDegree_C_mul_le _ _ 24 (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hR2 hK2)))

private lemma coeff_cA_24 {n : ℕ} (z : VecN n) (h23 : 23 < n) : (cA z h23).coeff 24 = 1 := by
  unfold cA
  have hN2 : (cN z (by omega) ^ 2).natDegree ≤ 16 := by
    rw [sq]; exact le_trans Polynomial.natDegree_mul_le (add_le_add (natDegree_cN_le z (by omega)) (natDegree_cN_le z (by omega)))
  have hR2 : (cR z (by omega) ^ 2).natDegree ≤ 16 := by
    rw [sq]; exact le_trans Polynomial.natDegree_mul_le (add_le_add (natDegree_cR_le z (by omega)) (natDegree_cR_le z (by omega)))
  have hK2 : (cK z (by omega) ^ 2).natDegree ≤ 16 := by
    rw [sq]; exact le_trans Polynomial.natDegree_mul_le (add_le_add (natDegree_cK_le z (by omega)) (natDegree_cK_le z (by omega)))
  simp only [coeff_add, coeff_sub, coeff_C_mul,
    coeff_gt_of_natDegree_le hN2 (by omega : 16 < 24),
    coeff_gt_of_natDegree_le hR2 (by omega : 16 < 24),
    coeff_gt_of_natDegree_le hK2 (by omega : 16 < 24)]
  have hM24 : (cM z (by omega) ^ 2).coeff 24 = 1 := by
    rw [sq, show (24 : ℕ) = 12 + 12 from rfl, coeff_mul_top (natDegree_cM_le z (by omega)) (natDegree_cM_le z (by omega)), coeff_cM_12]; ring
  rw [hM24]; ring

private lemma coeff_cA_23 {n : ℕ} (z : VecN n) (h23 : 23 < n) : (cA z h23).coeff 23 = 0 := by
  unfold cA
  have hN2 : (cN z (by omega) ^ 2).natDegree ≤ 16 := by
    rw [sq]; exact le_trans Polynomial.natDegree_mul_le (add_le_add (natDegree_cN_le z (by omega)) (natDegree_cN_le z (by omega)))
  have hR2 : (cR z (by omega) ^ 2).natDegree ≤ 16 := by
    rw [sq]; exact le_trans Polynomial.natDegree_mul_le (add_le_add (natDegree_cR_le z (by omega)) (natDegree_cR_le z (by omega)))
  have hK2 : (cK z (by omega) ^ 2).natDegree ≤ 16 := by
    rw [sq]; exact le_trans Polynomial.natDegree_mul_le (add_le_add (natDegree_cK_le z (by omega)) (natDegree_cK_le z (by omega)))
  simp only [coeff_add, coeff_sub, coeff_C_mul,
    coeff_gt_of_natDegree_le hN2 (by omega : 16 < 23),
    coeff_gt_of_natDegree_le hR2 (by omega : 16 < 23),
    coeff_gt_of_natDegree_le hK2 (by omega : 16 < 23)]
  have hM23 : (cM z (by omega) ^ 2).coeff 23 = 0 := by
    rw [sq, show (23 : ℕ) = 12 + 12 - 1 from rfl,
      coeff_mul_subtop (by omega) (by omega) (natDegree_cM_le z (by omega)) (natDegree_cM_le z (by omega)),
      coeff_cM_12, coeff_cM_11]; ring
  rw [hM23]; ring

private lemma natDegree_cB_le {n : ℕ} (z : VecN n) (h22 : 22 < n) : (cB z h22).natDegree ≤ 20 := by
  unfold cB
  have hMR : (cM z (by omega) * cR z (by omega)).natDegree ≤ 20 :=
    le_trans Polynomial.natDegree_mul_le (add_le_add (natDegree_cM_le z (by omega)) (natDegree_cR_le z (by omega)))
  have hNK : (cN z (by omega) * cK z (by omega)).natDegree ≤ 20 :=
    le_trans Polynomial.natDegree_mul_le (le_trans (add_le_add (natDegree_cN_le z (by omega)) (natDegree_cK_le z (by omega))) (by omega))
  exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hMR hNK)

private lemma coeff_cB_20 {n : ℕ} (z : VecN n) (h22 : 22 < n) : (cB z h22).coeff 20 = 1 := by
  unfold cB
  have hNK : (cN z (by omega) * cK z (by omega)).natDegree ≤ 16 :=
    le_trans Polynomial.natDegree_mul_le (add_le_add (natDegree_cN_le z (by omega)) (natDegree_cK_le z (by omega)))
  rw [coeff_sub, coeff_gt_of_natDegree_le hNK (by omega : 16 < 20), sub_zero]
  rw [show (20 : ℕ) = 12 + 8 from rfl, coeff_mul_top (natDegree_cM_le z (by omega)) (natDegree_cR_le z (by omega))]
  rw [coeff_cM_12, coeff_cR_8, one_mul]

private lemma coeff_cB_19 {n : ℕ} (z : VecN n) (h22 : 22 < n) : (cB z h22).coeff 19 = 0 := by
  unfold cB
  have hNK : (cN z (by omega) * cK z (by omega)).natDegree ≤ 16 :=
    le_trans Polynomial.natDegree_mul_le (add_le_add (natDegree_cN_le z (by omega)) (natDegree_cK_le z (by omega)))
  rw [coeff_sub, coeff_gt_of_natDegree_le hNK (by omega : 16 < 19), sub_zero]
  rw [show (19 : ℕ) = 12 + 8 - 1 from rfl,
    coeff_mul_subtop (by omega) (by omega) (natDegree_cM_le z (by omega)) (natDegree_cR_le z (by omega))]
  rw [coeff_cM_12, coeff_cR_7, coeff_cM_11, coeff_cR_8]; ring

theorem cubic6Poly_centered (z : VecN 31) :
    (cubic6Poly z).natDegree ≤ 32 ∧ (cubic6Poly z).coeff 32 = 1 ∧ (cubic6Poly z).coeff 31 = 0 := by
  let M := cM z (by omega); let R := cR z (by omega); let N := cN z (by omega)
  let H := cH z (by omega); let T := cT z (by omega)
  let P := (M + N) * (M - N)
  have hP_eq : P = M ^ 2 - N ^ 2 := by dsimp only [P]; ring
  have hP_deg : P.natDegree ≤ 24 := by
    rw [hP_eq]
    have hM2 : (M ^ 2).natDegree ≤ 24 := by
      rw [sq]; exact le_trans Polynomial.natDegree_mul_le (add_le_add (natDegree_cM_le z (by omega)) (natDegree_cM_le z (by omega)))
    have hN2 : (N ^ 2).natDegree ≤ 24 := by
      rw [sq]; exact le_trans Polynomial.natDegree_mul_le (le_trans (add_le_add (natDegree_cN_le z (by omega)) (natDegree_cN_le z (by omega))) (by omega))
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hM2 hN2)
  have hN2_deg : (N ^ 2).natDegree ≤ 16 := by
    rw [sq]; exact le_trans Polynomial.natDegree_mul_le (add_le_add (natDegree_cN_le z (by omega)) (natDegree_cN_le z (by omega)))
  have hP24 : P.coeff 24 = 1 := by
    rw [hP_eq, coeff_sub, coeff_gt_of_natDegree_le hN2_deg (by omega : 16 < 24), sub_zero,
      sq, show (24 : ℕ) = 12 + 12 from rfl, coeff_mul_top (natDegree_cM_le z (by omega)) (natDegree_cM_le z (by omega)), coeff_cM_12]; ring
  have hP23 : P.coeff 23 = 0 := by
    rw [hP_eq, coeff_sub, coeff_gt_of_natDegree_le hN2_deg (by omega : 16 < 23), sub_zero,
      sq, show (23 : ℕ) = 12 + 12 - 1 from rfl,
      coeff_mul_subtop (by omega) (by omega) (natDegree_cM_le z (by omega)) (natDegree_cM_le z (by omega)),
      coeff_cM_12, coeff_cM_11]; ring
  let F := P + C (z 20) * T + C (z 21) * H + C (z 22) * X ^ 4 + C (z 23) * X ^ 2 + C (z 24) * X
  let G := R + C (z 19)
  have hF_deg : F.natDegree ≤ 24 :=
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le hP_deg
        (natDegree_C_mul_le _ _ 24 (le_trans (natDegree_cT_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 24 (le_trans (natDegree_cH_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 24 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 24 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 24 (by compute_degree!))
  have hG_deg : G.natDegree ≤ 8 :=
    natDegree_add_le_of_degree_le (natDegree_cR_le z (by omega)) (by compute_degree!)
  have hF24 : F.coeff 24 = 1 := by
    dsimp only [F, T, H]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, hP24,
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 24),
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 24)]; norm_num
  have hF23 : F.coeff 23 = 0 := by
    dsimp only [F, T, H]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, hP23,
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 23),
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 23)]; norm_num
  have hG8 : G.coeff 8 = 1 := by dsimp only [G, R]; simp [coeff_cR_8]
  have hG7 : G.coeff 7 = 0 := by dsimp only [G, R]; simp [coeff_cR_7]
  refine ⟨?_, ?_, ?_⟩
  · unfold cubic6Poly; dsimp only
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (le_trans Polynomial.natDegree_mul_le (add_le_add hF_deg hG_deg))
        (natDegree_C_mul_le _ _ 32 (le_trans (natDegree_cT_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 32 (le_trans (natDegree_cH_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 32 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 32 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 32 (by compute_degree!)))
        (by compute_degree!)
  · unfold cubic6Poly; dsimp only
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 32),
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 32)]
    have hFG : (F * G).coeff 32 = 1 := by
      rw [show (32 : ℕ) = 24 + 8 from rfl, coeff_mul_top hF_deg hG_deg, hF24, hG8, one_mul]
    dsimp only [F, G, P, M, R, N, H, T] at hFG
    rw [hFG]; norm_num
  · unfold cubic6Poly; dsimp only
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 31),
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 31)]
    have hFG : (F * G).coeff 31 = 0 := by
      rw [show (31 : ℕ) = 24 + 8 - 1 from rfl, coeff_mul_subtop (by omega) (by omega) hF_deg hG_deg,
        hF24, hG7, hF23, hG8]; ring
    dsimp only [F, G, P, M, R, N, H, T] at hFG
    rw [hFG]; norm_num

theorem cubic7Poly_centered (z : VecN 43) :
    (cubic7Poly z).natDegree ≤ 44 ∧ (cubic7Poly z).coeff 44 = 1 ∧ (cubic7Poly z).coeff 43 = 0 := by
  let H := cH z (by omega); let T := cT z (by omega)
  let A := cA z (by omega); let B := cB z (by omega)
  let F := A + C (z 24) * B + C (z 25) * T + C (z 26) * H + C (z 27) * X ^ 4 +
    C (z 28) * X ^ 2 + C (z 29) * X + C (z 30)
  let G := B + C (z 31) * T + C (z 32) * H + C (z 33) * X ^ 4 +
    C (z 34) * X ^ 2 + C (z 35) * X + C (z 36)
  have hF_deg : F.natDegree ≤ 24 :=
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le (natDegree_cA_le z (by omega))
          (natDegree_C_mul_le _ _ 24 (le_trans (natDegree_cB_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 24 (le_trans (natDegree_cT_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 24 (le_trans (natDegree_cH_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 24 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 24 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 24 (by compute_degree!)))
        (by compute_degree!)
  have hG_deg : G.natDegree ≤ 20 :=
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_cB_le z (by omega))
        (natDegree_C_mul_le _ _ 20 (le_trans (natDegree_cT_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 20 (le_trans (natDegree_cH_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 20 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 20 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 20 (by compute_degree!)))
        (by compute_degree!)
  have hF24 : F.coeff 24 = 1 := by
    dsimp only [F, A, B, T, H]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_cA_24,
      coeff_gt_of_natDegree_le (natDegree_cB_le z (by omega)) (by omega : 20 < 24),
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 24),
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 24)]; norm_num
  have hF23 : F.coeff 23 = 0 := by
    dsimp only [F, A, B, T, H]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_cA_23,
      coeff_gt_of_natDegree_le (natDegree_cB_le z (by omega)) (by omega : 20 < 23),
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 23),
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 23)]; norm_num
  have hG20 : G.coeff 20 = 1 := by
    dsimp only [G, B, T, H]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_cB_20,
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 20),
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 20)]; norm_num
  have hG19 : G.coeff 19 = 0 := by
    dsimp only [G, B, T, H]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_cB_19,
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 19),
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 19)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold cubic7Poly; dsimp only
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (le_trans Polynomial.natDegree_mul_le (add_le_add hF_deg hG_deg))
        (natDegree_C_mul_le _ _ 44 (le_trans (natDegree_cT_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 44 (le_trans (natDegree_cH_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 44 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 44 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 44 (by compute_degree!)))
        (by compute_degree!)
  · unfold cubic7Poly; dsimp only
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 44),
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 44)]
    have hFG : (F * G).coeff 44 = 1 := by
      rw [show (44 : ℕ) = 24 + 20 from rfl, coeff_mul_top hF_deg hG_deg, hF24, hG20, one_mul]
    dsimp only [F, G, A, B, T, H] at hFG
    rw [hFG]; norm_num
  · unfold cubic7Poly; dsimp only
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 43),
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 43)]
    have hFG : (F * G).coeff 43 = 0 := by
      rw [show (43 : ℕ) = 24 + 20 - 1 from rfl, coeff_mul_subtop (by omega) (by omega) hF_deg hG_deg,
        hF24, hG19, hF23, hG20]; ring
    dsimp only [F, G, A, B, T, H] at hFG
    rw [hFG]; norm_num

theorem cubic8Poly_centered (z : VecN 55) :
    (cubic8Poly z).natDegree ≤ 56 ∧ (cubic8Poly z).coeff 56 = 1 ∧ (cubic8Poly z).coeff 55 = 0 := by
  let H := cH z (by omega); let T := cT z (by omega)
  let A := cA z (by omega); let B := cB z (by omega)
  let F0 := A + C (z 24) * X + C (z 25) * X ^ 2 + C (z 26) * X ^ 4 +
    C (z 27) * H + C (z 28) * T + C (z 29) * B
  let G0 := B + C (z 30) * X + C (z 31) * X ^ 2 + C (z 32) * X ^ 4 +
    C (z 33) * H + C (z 34) * T
  let Z := F0 * G0
  let P0 := Z + C (z 35) * X + C (z 36) * X ^ 2 + C (z 37) * X ^ 4 +
    C (z 38) * H + C (z 39) * T + C (z 40) * B + C (z 41) * A
  let Q0 := T + C (z 42) * X + C (z 43) * X ^ 2 + C (z 44) * X ^ 4 + C (z 45) * H
  have hF0_deg : F0.natDegree ≤ 24 :=
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_cA_le z (by omega))
        (natDegree_C_mul_le _ _ 24 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 24 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 24 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 24 (le_trans (natDegree_cH_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 24 (le_trans (natDegree_cT_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 24 (le_trans (natDegree_cB_le z (by omega)) (by omega)))
  have hG0_deg : G0.natDegree ≤ 20 :=
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_cB_le z (by omega))
        (natDegree_C_mul_le _ _ 20 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 20 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 20 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 20 (le_trans (natDegree_cH_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 20 (le_trans (natDegree_cT_le z (by omega)) (by omega)))
  have hF0_24 : F0.coeff 24 = 1 := by
    dsimp only [F0, A, H, T, B]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_cA_24,
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 24),
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 24),
      coeff_gt_of_natDegree_le (natDegree_cB_le z (by omega)) (by omega : 20 < 24)]; norm_num
  have hF0_23 : F0.coeff 23 = 0 := by
    dsimp only [F0, A, H, T, B]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_cA_23,
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 23),
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 23),
      coeff_gt_of_natDegree_le (natDegree_cB_le z (by omega)) (by omega : 20 < 23)]; norm_num
  have hG0_20 : G0.coeff 20 = 1 := by
    dsimp only [G0, B, H, T]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_cB_20,
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 20),
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 20)]; norm_num
  have hG0_19 : G0.coeff 19 = 0 := by
    dsimp only [G0, B, H, T]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_cB_19,
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 19),
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 19)]; norm_num
  have hZ_deg : Z.natDegree ≤ 44 := le_trans Polynomial.natDegree_mul_le (add_le_add hF0_deg hG0_deg)
  have hZ44 : Z.coeff 44 = 1 := by
    dsimp only [Z]; rw [show (44 : ℕ) = 24 + 20 from rfl, coeff_mul_top hF0_deg hG0_deg, hF0_24, hG0_20, one_mul]
  have hZ43 : Z.coeff 43 = 0 := by
    dsimp only [Z]; rw [show (43 : ℕ) = 24 + 20 - 1 from rfl,
      coeff_mul_subtop (by omega) (by omega) hF0_deg hG0_deg, hF0_24, hG0_19, hF0_23, hG0_20]; ring
  have hP0_deg : P0.natDegree ≤ 44 :=
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le hZ_deg
          (natDegree_C_mul_le _ _ 44 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 44 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 44 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 44 (le_trans (natDegree_cH_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 44 (le_trans (natDegree_cT_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 44 (le_trans (natDegree_cB_le z (by omega)) (by omega))))
        (natDegree_C_mul_le _ _ 44 (le_trans (natDegree_cA_le z (by omega)) (by omega)))
  have hQ0_deg : Q0.natDegree ≤ 12 :=
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_cT_le z (by omega))
        (natDegree_C_mul_le _ _ 12 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 12 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 12 (by compute_degree!)))
        (natDegree_C_mul_le _ _ 12 (le_trans (natDegree_cH_le z (by omega)) (by omega)))
  have hP0_44 : P0.coeff 44 = 1 := by
    dsimp only [P0, H, T, B, A]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, hZ44,
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 44),
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 44),
      coeff_gt_of_natDegree_le (natDegree_cB_le z (by omega)) (by omega : 20 < 44),
      coeff_gt_of_natDegree_le (natDegree_cA_le z (by omega)) (by omega : 24 < 44)]; norm_num
  have hP0_43 : P0.coeff 43 = 0 := by
    dsimp only [P0, H, T, B, A]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, hZ43,
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 43),
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 43),
      coeff_gt_of_natDegree_le (natDegree_cB_le z (by omega)) (by omega : 20 < 43),
      coeff_gt_of_natDegree_le (natDegree_cA_le z (by omega)) (by omega : 24 < 43)]; norm_num
  have hQ0_12 : Q0.coeff 12 = 1 := by
    dsimp only [Q0, T, H]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_cT_12,
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 12)]; norm_num
  have hQ0_11 : Q0.coeff 11 = 0 := by
    dsimp only [Q0, T, H]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_cT_11,
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 11)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold cubic8Poly; dsimp only
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
          (le_trans Polynomial.natDegree_mul_le (add_le_add hP0_deg hQ0_deg))
          (natDegree_C_mul_le _ _ 56 (by compute_degree!)))
          (natDegree_C_mul_le _ _ 56 (by compute_degree!)))
          (natDegree_C_mul_le _ _ 56 (by compute_degree!)))
          (natDegree_C_mul_le _ _ 56 (le_trans (natDegree_cH_le z (by omega)) (by omega))))
          (natDegree_C_mul_le _ _ 56 (le_trans (natDegree_cT_le z (by omega)) (by omega))))
          (natDegree_C_mul_le _ _ 56 (le_trans (natDegree_cB_le z (by omega)) (by omega))))
          (natDegree_C_mul_le _ _ 56 (le_trans (natDegree_cA_le z (by omega)) (by omega))))
          (natDegree_C_mul_le _ _ 56 (le_trans hZ_deg (by omega))))
          (by compute_degree!)
  · unfold cubic8Poly; dsimp only
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 56),
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 56),
      coeff_gt_of_natDegree_le (natDegree_cB_le z (by omega)) (by omega : 20 < 56),
      coeff_gt_of_natDegree_le (natDegree_cA_le z (by omega)) (by omega : 24 < 56)]
    have hZ56 : Z.coeff 56 = 0 := coeff_gt_of_natDegree_le hZ_deg (by omega : 44 < 56)
    have hPQ : (P0 * Q0).coeff 56 = 1 := by
      rw [show (56 : ℕ) = 44 + 12 from rfl, coeff_mul_top hP0_deg hQ0_deg, hP0_44, hQ0_12, one_mul]
    dsimp only [P0, Q0, Z, F0, G0, A, B, T, H] at hZ56 hPQ
    rw [hZ56, hPQ]; norm_num
  · unfold cubic8Poly; dsimp only
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      coeff_gt_of_natDegree_le (natDegree_cH_le z (by omega)) (by omega : 8 < 55),
      coeff_gt_of_natDegree_le (natDegree_cT_le z (by omega)) (by omega : 12 < 55),
      coeff_gt_of_natDegree_le (natDegree_cB_le z (by omega)) (by omega : 20 < 55),
      coeff_gt_of_natDegree_le (natDegree_cA_le z (by omega)) (by omega : 24 < 55)]
    have hZ55 : Z.coeff 55 = 0 := coeff_gt_of_natDegree_le hZ_deg (by omega : 44 < 55)
    have hPQ : (P0 * Q0).coeff 55 = 0 := by
      rw [show (55 : ℕ) = 44 + 12 - 1 from rfl, coeff_mul_subtop (by omega) (by omega) hP0_deg hQ0_deg,
        hP0_44, hQ0_11, hP0_43, hQ0_12]; ring
    dsimp only [P0, Q0, Z, F0, G0, A, B, T, H] at hZ55 hPQ
    rw [hZ55, hPQ]; norm_num

/-! ### 5. Exact Algebraic Projections Eq. (5) (`8 → 7`) & Eq. (6) (`7 → 6`) -/

/-- Eq. (5) (`CUBIC-LINE.md`): exact `8 → 7` projection identity relating `Y_8` and `Y_7`. -/
theorem projection_8_to_7 (F0 G0 P T J D : ℝ[X]) (f g d : ℝ) :
    let Z := F0 * G0
    let Y8 := (Z + P) * (T + J) + D
    let Y7 := (F0 + C f) * (G0 + C g) + (P - C f * G0 - C g * F0) + C (d - f * g)
    Y8 = Y7 * (T + J) + D - C d * (T + J) := by
  dsimp only
  simp only [map_sub, map_mul]
  ring

/-- Eq. (6) (`CUBIC-LINE.md`): exact `7 → 6` projection identity (polar pair to single product). -/
theorem projection_7_to_6 (M R N K u w : ℝ[X]) (t f : ℝ) :
    let κ := t ^ 2
    let A := M ^ 2 - N ^ 2 + C κ * (R ^ 2 - K ^ 2)
    let B := M * R - N * K
    let M6 := M + C t * R
    let N6 := N + C t * K
    let Y6 := ((M6 + N6) * (M6 - N6) + u) * (R + C (f / (κ ^ 2))) + w
    Y6 = (A + C (2 * t) * B + u) * (R + C (f / (t ^ 4))) + w := by
  dsimp only
  have h1 : (M + C t * R + (N + C t * K)) * (M + C t * R - (N + C t * K)) =
      M ^ 2 - N ^ 2 + C (t ^ 2) * (R ^ 2 - K ^ 2) + C (2 * t) * (M * R - N * K) := by
    simp only [C_pow, C_mul, C_ofNat]
    ring
  rw [h1]
  have h2 : (t ^ 2) ^ 2 = t ^ 4 := by ring
  rw [h2]

/-! ### 6. Analyticity of `cubic6Map`, `cubic7Map`, `cubic8Map` -/

private lemma cL_analytic {n : ℕ} (h0 : 0 < n) (h1 : 1 < n) (z : VecN n) :
    PolyAnalyticAt n (fun w => cL w h0 h1) z := by
  unfold cL
  exact polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_const _ _)
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨0, h0⟩ z) (polyAnalyticAt_const _ _)))
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨1, h1⟩ z) (polyAnalyticAt_const _ _))

private lemma cH_analytic {n : ℕ} (h7 : 7 < n) (z : VecN n) :
    PolyAnalyticAt n (fun w => cH w h7) z := by
  unfold cH
  exact polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
    (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_const _ _)
      (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨2, by omega⟩ z) (polyAnalyticAt_const _ _)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨3, by omega⟩ z) (polyAnalyticAt_const _ _)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨4, by omega⟩ z) (polyAnalyticAt_const _ _)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨5, by omega⟩ z) (polyAnalyticAt_const _ _)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨6, by omega⟩ z) (polyAnalyticAt_const _ _)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨7, by omega⟩ z) (polyAnalyticAt_const _ _))

private lemma cT_analytic {n : ℕ} (h7 : 7 < n) (z : VecN n) :
    PolyAnalyticAt n (fun w => cT w h7) z :=
  polyAnalyticAt_mul (cH_analytic h7 z) (cL_analytic (by omega) (by omega) z)

private lemma cM_analytic {n : ℕ} (h11 : 11 < n) (z : VecN n) :
    PolyAnalyticAt n (fun w => cM w h11) z := by
  unfold cM
  exact polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
    (cT_analytic (by omega) z)
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨8, by omega⟩ z) (cH_analytic (by omega) z)))
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨9, by omega⟩ z) (polyAnalyticAt_const _ _)))
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨10, by omega⟩ z) (polyAnalyticAt_const _ _)))
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨11, by omega⟩ z) (polyAnalyticAt_const _ _))

private lemma cR_analytic {n : ℕ} (h14 : 14 < n) (z : VecN n) :
    PolyAnalyticAt n (fun w => cR w h14) z := by
  unfold cR
  exact polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
    (cH_analytic (by omega) z)
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨12, by omega⟩ z) (polyAnalyticAt_const _ _)))
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨13, by omega⟩ z) (polyAnalyticAt_const _ _)))
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨14, by omega⟩ z) (polyAnalyticAt_const _ _))

private lemma cN_analytic {n : ℕ} (h18 : 18 < n) (z : VecN n) :
    PolyAnalyticAt n (fun w => cN w h18) z := by
  unfold cN
  exact polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨15, by omega⟩ z) (cH_analytic (by omega) z))
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨16, by omega⟩ z) (polyAnalyticAt_const _ _)))
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨17, by omega⟩ z) (polyAnalyticAt_const _ _)))
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨18, by omega⟩ z) (polyAnalyticAt_const _ _))

private lemma cK_analytic {n : ℕ} (h22 : 22 < n) (z : VecN n) :
    PolyAnalyticAt n (fun w => cK w h22) z := by
  unfold cK
  exact polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨19, by omega⟩ z) (cH_analytic (by omega) z))
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨20, by omega⟩ z) (polyAnalyticAt_const _ _)))
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨21, by omega⟩ z) (polyAnalyticAt_const _ _)))
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨22, by omega⟩ z) (polyAnalyticAt_const _ _))

private lemma cA_analytic {n : ℕ} (h23 : 23 < n) (z : VecN n) :
    PolyAnalyticAt n (fun w => cA w h23) z := by
  unfold cA
  have hM := cM_analytic (by omega) z
  have hN := cN_analytic (by omega) z
  have hR := cR_analytic (by omega) z
  have hK := cK_analytic (by omega) z
  simpa [sq] using polyAnalyticAt_add
    (polyAnalyticAt_sub (polyAnalyticAt_mul hM hM) (polyAnalyticAt_mul hN hN))
    (polyAnalyticAt_mul (polyAnalyticAt_coord ⟨23, h23⟩ z)
      (polyAnalyticAt_sub (polyAnalyticAt_mul hR hR) (polyAnalyticAt_mul hK hK)))

private lemma cB_analytic {n : ℕ} (h22 : 22 < n) (z : VecN n) :
    PolyAnalyticAt n (fun w => cB w h22) z :=
  polyAnalyticAt_sub (polyAnalyticAt_mul (cM_analytic (by omega) z) (cR_analytic (by omega) z))
    (polyAnalyticAt_mul (cN_analytic (by omega) z) (cK_analytic (by omega) z))

theorem cubic6Map_analyticAt (z : VecN 31) : AnalyticAt ℝ cubic6Map z := by
  rw [analyticAt_pi_iff]
  intro i
  have hH := cH_analytic (n := 31) (by omega) z
  have hT := cT_analytic (n := 31) (by omega) z
  have hM := cM_analytic (n := 31) (by omega) z
  have hR := cR_analytic (n := 31) (by omega) z
  have hN := cN_analytic (n := 31) (by omega) z
  have hP := polyAnalyticAt_mul (polyAnalyticAt_add hM hN) (polyAnalyticAt_sub hM hN)
  have hF := polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
    (polyAnalyticAt_add hP (polyAnalyticAt_mul (polyAnalyticAt_coord 20 z) hT))
    (polyAnalyticAt_mul (polyAnalyticAt_coord 21 z) hH))
    (polyAnalyticAt_mul (polyAnalyticAt_coord 22 z) (polyAnalyticAt_const (X ^ 4) z)))
    (polyAnalyticAt_mul (polyAnalyticAt_coord 23 z) (polyAnalyticAt_const (X ^ 2) z)))
    (polyAnalyticAt_mul (polyAnalyticAt_coord 24 z) (polyAnalyticAt_const X z))
  have hG := polyAnalyticAt_add hR (polyAnalyticAt_coord 19 z)
  have hY : PolyAnalyticAt 31 (fun w => cubic6Poly w - X ^ 3) z :=
    polyAnalyticAt_sub (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
      (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_mul hF hG)
        (polyAnalyticAt_mul (polyAnalyticAt_coord 25 z) hT))
        (polyAnalyticAt_mul (polyAnalyticAt_coord 26 z) hH))
        (polyAnalyticAt_mul (polyAnalyticAt_coord 27 z) (polyAnalyticAt_const (X ^ 4) z)))
        (polyAnalyticAt_mul (polyAnalyticAt_coord 28 z) (polyAnalyticAt_const (X ^ 2) z)))
        (polyAnalyticAt_mul (polyAnalyticAt_coord 29 z) (polyAnalyticAt_const X z)))
        (polyAnalyticAt_coord 30 z)) (polyAnalyticAt_const (X ^ 3) z)
  exact hY i.val

theorem cubic7Map_analyticAt (z : VecN 43) : AnalyticAt ℝ cubic7Map z := by
  rw [analyticAt_pi_iff]
  intro i
  have hH := cH_analytic (n := 43) (by omega) z
  have hT := cT_analytic (n := 43) (by omega) z
  have hA := cA_analytic (n := 43) (by omega) z
  have hB := cB_analytic (n := 43) (by omega) z
  have hF := polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
    (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add hA
      (polyAnalyticAt_mul (polyAnalyticAt_coord 24 z) hB))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 25 z) hT))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 26 z) hH))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 27 z) (polyAnalyticAt_const (X ^ 4) z)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 28 z) (polyAnalyticAt_const (X ^ 2) z)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 29 z) (polyAnalyticAt_const X z)))
      (polyAnalyticAt_coord 30 z)
  have hG := polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
    (polyAnalyticAt_add (polyAnalyticAt_add hB
      (polyAnalyticAt_mul (polyAnalyticAt_coord 31 z) hT))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 32 z) hH))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 33 z) (polyAnalyticAt_const (X ^ 4) z)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 34 z) (polyAnalyticAt_const (X ^ 2) z)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 35 z) (polyAnalyticAt_const X z)))
      (polyAnalyticAt_coord 36 z)
  have hY : PolyAnalyticAt 43 (fun w => cubic7Poly w - X ^ 3) z :=
    polyAnalyticAt_sub (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
      (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_mul hF hG)
        (polyAnalyticAt_mul (polyAnalyticAt_coord 37 z) hT))
        (polyAnalyticAt_mul (polyAnalyticAt_coord 38 z) hH))
        (polyAnalyticAt_mul (polyAnalyticAt_coord 39 z) (polyAnalyticAt_const (X ^ 4) z)))
        (polyAnalyticAt_mul (polyAnalyticAt_coord 40 z) (polyAnalyticAt_const (X ^ 2) z)))
        (polyAnalyticAt_mul (polyAnalyticAt_coord 41 z) (polyAnalyticAt_const X z)))
        (polyAnalyticAt_coord 42 z)) (polyAnalyticAt_const (X ^ 3) z)
  exact hY i.val

theorem cubic8Map_analyticAt (z : VecN 55) : AnalyticAt ℝ cubic8Map z := by
  rw [analyticAt_pi_iff]
  intro i
  have hH := cH_analytic (n := 55) (by omega) z
  have hT := cT_analytic (n := 55) (by omega) z
  have hA := cA_analytic (n := 55) (by omega) z
  have hB := cB_analytic (n := 55) (by omega) z
  have hF0 := polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
    (polyAnalyticAt_add (polyAnalyticAt_add hA
      (polyAnalyticAt_mul (polyAnalyticAt_coord 24 z) (polyAnalyticAt_const X z)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 25 z) (polyAnalyticAt_const (X ^ 2) z)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 26 z) (polyAnalyticAt_const (X ^ 4) z)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 27 z) hH))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 28 z) hT))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 29 z) hB)
  have hG0 := polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
    (polyAnalyticAt_add hB
      (polyAnalyticAt_mul (polyAnalyticAt_coord 30 z) (polyAnalyticAt_const X z)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 31 z) (polyAnalyticAt_const (X ^ 2) z)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 32 z) (polyAnalyticAt_const (X ^ 4) z)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 33 z) hH))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 34 z) hT)
  have hZ := polyAnalyticAt_mul hF0 hG0
  have hP0 := polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
    (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add hZ
      (polyAnalyticAt_mul (polyAnalyticAt_coord 35 z) (polyAnalyticAt_const X z)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 36 z) (polyAnalyticAt_const (X ^ 2) z)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 37 z) (polyAnalyticAt_const (X ^ 4) z)))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 38 z) hH))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 39 z) hT))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 40 z) hB))
      (polyAnalyticAt_mul (polyAnalyticAt_coord 41 z) hA)
  have hQ0 := polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add hT
    (polyAnalyticAt_mul (polyAnalyticAt_coord 42 z) (polyAnalyticAt_const X z)))
    (polyAnalyticAt_mul (polyAnalyticAt_coord 43 z) (polyAnalyticAt_const (X ^ 2) z)))
    (polyAnalyticAt_mul (polyAnalyticAt_coord 44 z) (polyAnalyticAt_const (X ^ 4) z)))
    (polyAnalyticAt_mul (polyAnalyticAt_coord 45 z) hH)
  have hY : PolyAnalyticAt 55 (fun w => cubic8Poly w - X ^ 3) z :=
    polyAnalyticAt_sub (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
      (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
        (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_mul hP0 hQ0)
          (polyAnalyticAt_mul (polyAnalyticAt_coord 46 z) (polyAnalyticAt_const X z)))
          (polyAnalyticAt_mul (polyAnalyticAt_coord 47 z) (polyAnalyticAt_const (X ^ 2) z)))
          (polyAnalyticAt_mul (polyAnalyticAt_coord 48 z) (polyAnalyticAt_const (X ^ 4) z)))
          (polyAnalyticAt_mul (polyAnalyticAt_coord 49 z) hH))
          (polyAnalyticAt_mul (polyAnalyticAt_coord 50 z) hT))
          (polyAnalyticAt_mul (polyAnalyticAt_coord 51 z) hB))
          (polyAnalyticAt_mul (polyAnalyticAt_coord 52 z) hA))
          (polyAnalyticAt_mul (polyAnalyticAt_coord 53 z) hZ))
          (polyAnalyticAt_coord 54 z)) (polyAnalyticAt_const (X ^ 3) z)
  exact hY i.val

/-! ### 7. `B224` Forward & Jacobian Evaluators -/

def pX1 : List B224 := pPower 1
def pX2 : List B224 := pPower 2
def pX3 : List B224 := pPower 3
def pX4 : List B224 := pPower 4
def pX5 : List B224 := pPower 5
def pX6 : List B224 := pPower 6
def pX8 : List B224 := pPower 8
def pP1 : List B224 := pPower 0
def bTwo : B224 := ⟨2 * U224, 0⟩

def pLin (zs : List B224) (start : Nat) (basis : List (List B224)) : List B224 :=
  (basis.zipIdx).foldl (fun acc (b, j) => pAdd acc (pScale (zs.getD (start + j) bZero) b)) []

structure BaseBall where
  L : List B224
  H : List B224
  T : List B224
  M : List B224
  R : List B224
  N : List B224
  deriving DecidableEq

def evalBaseBall (zs : List B224) : BaseBall :=
  let L := pAdd pX4 (pLin zs 0 [pX2, pX1])
  let H := pAdd pX8 (pLin zs 2 [pX6, pX5, pX4, pX3, pX2, pX1])
  let T := pMul H L
  let V := [H, pX4, pX2, pX1]
  let M := pAdd T (pLin zs 8 V)
  let R := pAdd H (pLin zs 12 [pX4, pX2, pX1])
  let N := pLin zs 15 V
  ⟨L, H, T, M, R, N⟩

structure PolarBall where
  base : BaseBall
  K : List B224
  A : List B224
  B : List B224
  deriving DecidableEq

def evalPolarBall (zs : List B224) : PolarBall :=
  let base := evalBaseBall zs
  let V := [base.H, pX4, pX2, pX1]
  let K := pLin zs 19 V
  let A := pAdd (pSub (pMul base.M base.M) (pMul base.N base.N))
    (pScale (zs.getD 23 bZero) (pSub (pMul base.R base.R) (pMul K K)))
  let B := pSub (pMul base.M base.R) (pMul base.N K)
  ⟨base, K, A, B⟩

structure C6Ball where
  base : BaseBall
  P : List B224
  F : List B224
  G : List B224
  out : List B224
  deriving DecidableEq

def evalC6Ball (zs : List B224) : C6Ball :=
  let base := evalBaseBall zs
  let Ub := [base.T, base.H, pX4, pX2, pX1]
  let U0 := [base.T, base.H, pX4, pX2, pX1, pP1]
  let P := pMul (pAdd base.M base.N) (pSub base.M base.N)
  let F := pAdd P (pLin zs 20 Ub)
  let G := pAdd base.R (pScale (zs.getD 19 bZero) pP1)
  let Y := pSub (pAdd (pMul F G) (pLin zs 25 U0)) pX3
  ⟨base, P, F, G, Y⟩

structure C7Ball where
  pol : PolarBall
  F : List B224
  G : List B224
  out : List B224
  deriving DecidableEq

def evalC7Ball (zs : List B224) : C7Ball :=
  let pol := evalPolarBall zs
  let U0 := [pol.base.T, pol.base.H, pX4, pX2, pX1, pP1]
  let F := pAdd (pAdd pol.A (pScale (zs.getD 24 bZero) pol.B)) (pLin zs 25 U0)
  let G := pAdd pol.B (pLin zs 31 U0)
  let Y := pSub (pAdd (pMul F G) (pLin zs 37 U0)) pX3
  ⟨pol, F, G, Y⟩

structure C8Ball where
  pol : PolarBall
  F0 : List B224
  G0 : List B224
  Z : List B224
  P0 : List B224
  Q0 : List B224
  out : List B224
  deriving DecidableEq

def evalC8Ball (zs : List B224) : C8Ball :=
  let pol := evalPolarBall zs
  let old := [pX1, pX2, pX4, pol.base.H, pol.base.T, pol.B, pol.A]
  let F0 := pAdd pol.A (pLin zs 24 (old.take 6))
  let G0 := pAdd pol.B (pLin zs 30 (old.take 5))
  let Z := pMul F0 G0
  let P0 := pAdd Z (pLin zs 35 old)
  let Q0 := pAdd pol.base.T (pLin zs 42 (old.take 4))
  let Y := pSub (pAdd (pMul P0 Q0) (pLin zs 46 (old ++ [Z, pP1]))) pX3
  ⟨pol, F0, G0, Z, P0, Q0, Y⟩

def dBaseBall (zs : List B224) (b : BaseBall) (k : Nat) :
    List B224 × List B224 × List B224 × List B224 × List B224 × List B224 :=
  let V := [b.H, pX4, pX2, pX1]
  let dL := match k with | 0 => pX2 | 1 => pX1 | _ => []
  let dH := match k with
    | 2 => pX6 | 3 => pX5 | 4 => pX4 | 5 => pX3 | 6 => pX2 | 7 => pX1 | _ => []
  let dT := pAdd (pMul dH b.L) (pMul b.H dL)
  let dM0 := pAdd dT (pScale (zs.getD 8 bZero) dH)
  let dM := if 8 ≤ k && k < 12 then pAdd dM0 (V.getD (k - 8) []) else dM0
  let dR := if 12 ≤ k && k < 15 then pAdd dH ([pX4, pX2, pX1].getD (k - 12) []) else dH
  let dN0 := pScale (zs.getD 15 bZero) dH
  let dN := if 15 ≤ k && k < 19 then pAdd dN0 (V.getD (k - 15) []) else dN0
  (dL, dH, dT, dM, dR, dN)

def evalC6JacCol (zs : List B224) (st : C6Ball) (k : Nat) : List B224 :=
  let b := st.base
  let (_, dH, dT, dM, dR, dN) := dBaseBall zs b k
  let Ub := [b.T, b.H, pX4, pX2, pX1]
  let U0 := [b.T, b.H, pX4, pX2, pX1, pP1]
  let dP := pAdd (pMul (pAdd dM dN) (pSub b.M b.N)) (pMul (pAdd b.M b.N) (pSub dM dN))
  let dF0 := pAdd dP (pAdd (pScale (zs.getD 20 bZero) dT) (pScale (zs.getD 21 bZero) dH))
  let dF := if 20 ≤ k && k < 25 then pAdd dF0 (Ub.getD (k - 20) []) else dF0
  let dG := if k == 19 then pAdd dR pP1 else dR
  let dY0 := pAdd (pAdd (pMul dF st.G) (pMul st.F dG))
    (pAdd (pScale (zs.getD 25 bZero) dT) (pScale (zs.getD 26 bZero) dH))
  let dY := if 25 ≤ k && k < 31 then pAdd dY0 (U0.getD (k - 25) []) else dY0
  (List.range 31).map (fun p => pGet dY p)

def dPolarBall (zs : List B224) (pol : PolarBall) (k : Nat) :
    List B224 × List B224 × List B224 × List B224 × List B224 :=
  let b := pol.base
  let (_, dH, dT, dM, dR, dN) := dBaseBall zs b k
  let V := [b.H, pX4, pX2, pX1]
  let dK0 := pScale (zs.getD 19 bZero) dH
  let dK := if 19 ≤ k && k < 23 then pAdd dK0 (V.getD (k - 19) []) else dK0
  let dA0 := pSub (pScale bTwo (pMul b.M dM)) (pScale bTwo (pMul b.N dN))
  let dA1 := pAdd dA0 (pScale (zs.getD 23 bZero)
    (pSub (pScale bTwo (pMul b.R dR)) (pScale bTwo (pMul pol.K dK))))
  let dA := if k == 23 then pAdd dA1 (pSub (pMul b.R b.R) (pMul pol.K pol.K)) else dA1
  let dB := pSub (pAdd (pMul dM b.R) (pMul b.M dR)) (pAdd (pMul dN pol.K) (pMul b.N dK))
  (dH, dT, dK, dA, dB)

def evalC7JacCol (zs : List B224) (st : C7Ball) (k : Nat) : List B224 :=
  let pol := st.pol; let b := pol.base
  let (dH, dT, _, dA, dB) := dPolarBall zs pol k
  let U0 := [b.T, b.H, pX4, pX2, pX1, pP1]
  let dF0 := pAdd (pAdd dA (pScale (zs.getD 24 bZero) dB))
    (pAdd (pScale (zs.getD 25 bZero) dT) (pScale (zs.getD 26 bZero) dH))
  let dF1 := if k == 24 then pAdd dF0 pol.B else dF0
  let dF := if 25 ≤ k && k < 31 then pAdd dF1 (U0.getD (k - 25) []) else dF1
  let dG0 := pAdd dB (pAdd (pScale (zs.getD 31 bZero) dT) (pScale (zs.getD 32 bZero) dH))
  let dG := if 31 ≤ k && k < 37 then pAdd dG0 (U0.getD (k - 31) []) else dG0
  let dY0 := pAdd (pAdd (pMul dF st.G) (pMul st.F dG))
    (pAdd (pScale (zs.getD 37 bZero) dT) (pScale (zs.getD 38 bZero) dH))
  let dY := if 37 ≤ k && k < 43 then pAdd dY0 (U0.getD (k - 37) []) else dY0
  (List.range 43).map (fun p => pGet dY p)

def evalC8JacCol (zs : List B224) (st : C8Ball) (k : Nat) : List B224 :=
  let pol := st.pol; let b := pol.base
  let (dH, dT, _, dA, dB) := dPolarBall zs pol k
  let old := [pX1, pX2, pX4, b.H, b.T, pol.B, pol.A]
  let dF0a := pAdd dA (pAdd (pScale (zs.getD 27 bZero) dH)
    (pAdd (pScale (zs.getD 28 bZero) dT) (pScale (zs.getD 29 bZero) dB)))
  let dF0 := if 24 ≤ k && k < 30 then pAdd dF0a (old.getD (k - 24) []) else dF0a
  let dG0a := pAdd dB (pAdd (pScale (zs.getD 33 bZero) dH) (pScale (zs.getD 34 bZero) dT))
  let dG0 := if 30 ≤ k && k < 35 then pAdd dG0a (old.getD (k - 30) []) else dG0a
  let dZ := pAdd (pMul dF0 st.G0) (pMul st.F0 dG0)
  let dP0a := pAdd dZ (pAdd (pScale (zs.getD 38 bZero) dH)
    (pAdd (pScale (zs.getD 39 bZero) dT) (pAdd (pScale (zs.getD 40 bZero) dB) (pScale (zs.getD 41 bZero) dA))))
  let dP0 := if 35 ≤ k && k < 42 then pAdd dP0a (old.getD (k - 35) []) else dP0a
  let dQ0a := pAdd dT (pScale (zs.getD 45 bZero) dH)
  let dQ0 := if 42 ≤ k && k < 46 then pAdd dQ0a (old.getD (k - 42) []) else dQ0a
  let dY0 := pAdd (pAdd (pMul dP0 st.Q0) (pMul st.P0 dQ0))
    (pAdd (pScale (zs.getD 49 bZero) dH) (pAdd (pScale (zs.getD 50 bZero) dT)
      (pAdd (pScale (zs.getD 51 bZero) dB) (pAdd (pScale (zs.getD 52 bZero) dA) (pScale (zs.getD 53 bZero) dZ)))))
  let dY := if 46 ≤ k && k < 55 then pAdd dY0 ((old ++ [st.Z, pP1]).getD (k - 46) []) else dY0
  (List.range 55).map (fun p => pGet dY p)

/-! ### 8. Soundness of `B224` Forward & Jacobian Evaluators -/

private lemma pX1_mem : PolyMem (X : ℝ[X]) pX1 := by unfold pX1; simpa using polyMem_power 1
private lemma pX2_mem : PolyMem (X ^ 2 : ℝ[X]) pX2 := polyMem_power 2
private lemma pX3_mem : PolyMem (X ^ 3 : ℝ[X]) pX3 := polyMem_power 3
private lemma pX4_mem : PolyMem (X ^ 4 : ℝ[X]) pX4 := polyMem_power 4
private lemma pX5_mem : PolyMem (X ^ 5 : ℝ[X]) pX5 := polyMem_power 5
private lemma pX6_mem : PolyMem (X ^ 6 : ℝ[X]) pX6 := polyMem_power 6
private lemma pX8_mem : PolyMem (X ^ 8 : ℝ[X]) pX8 := polyMem_power 8
private lemma pP1_mem : PolyMem (1 : ℝ[X]) pP1 := by unfold pP1; simpa using polyMem_power 0
private lemma bTwo_mem : bTwo.Mem (2 : ℝ) := by
  unfold bTwo B224.Mem
  have hU : ((U224 : Int) : ℝ) = U224R := by unfold U224 U224R; norm_num
  have hU0 : (U224R : ℝ) ≠ 0 := ne_of_gt U224R_pos
  push_cast; rw [hU]; field_simp [hU0]; simp

private lemma polyMem_add_nil {q : List B224} {P : ℝ[X]} (hP : PolyMem P q) :
    PolyMem P (pAdd [] q) := by
  simpa [zero_add] using polyMem_add polyMem_zero hP

lemma pGet_getD (l : List B224) (i : Nat) : pGet l i = l.getD i bZero := by
  induction l generalizing i with
  | nil => rfl
  | cons a tl ih => cases i with | zero => rfl | succ i => exact ih i

structure BaseMem {n : ℕ} (z : VecN n) (h18 : 18 < n) (b : BaseBall) : Prop where
  L : PolyMem (cL z (by omega) (by omega)) b.L
  H : PolyMem (cH z (by omega)) b.H
  T : PolyMem (cT z (by omega)) b.T
  M : PolyMem (cM z (by omega)) b.M
  R : PolyMem (cR z (by omega)) b.R
  N : PolyMem (cN z h18) b.N

theorem evalBaseBall_sound {n : ℕ} {z : VecN n} {zs : List B224} (h18 : 18 < n)
    (hzs : ∀ i : Fin n, (zs.getD i.val bZero).Mem (z i)) :
    BaseMem z h18 (evalBaseBall zs) := by
  have hz : ∀ (k : Nat) (hk : k < n), (zs.getD k bZero).Mem (z ⟨k, hk⟩) := fun k hk => hzs ⟨k, hk⟩
  have hL : PolyMem (cL z (by omega) (by omega)) (evalBaseBall zs).L := by
    unfold evalBaseBall cL pLin; dsimp only [List.zipIdx, List.foldl]
    have h1 := polyMem_add_nil (polyMem_scale (hz 0 (by omega)) pX2_mem)
    have h2 := polyMem_add h1 (polyMem_scale (hz 1 (by omega)) pX1_mem)
    simpa [add_assoc] using polyMem_add pX4_mem h2
  have hH : PolyMem (cH z (by omega)) (evalBaseBall zs).H := by
    unfold evalBaseBall cH pLin; dsimp only [List.zipIdx, List.foldl]
    have s0 := polyMem_add_nil (polyMem_scale (hz 2 (by omega)) pX6_mem)
    have s1 := polyMem_add s0 (polyMem_scale (hz 3 (by omega)) pX5_mem)
    have s2 := polyMem_add s1 (polyMem_scale (hz 4 (by omega)) pX4_mem)
    have s3 := polyMem_add s2 (polyMem_scale (hz 5 (by omega)) pX3_mem)
    have s4 := polyMem_add s3 (polyMem_scale (hz 6 (by omega)) pX2_mem)
    have s5 := polyMem_add s4 (polyMem_scale (hz 7 (by omega)) pX1_mem)
    simpa [add_assoc] using polyMem_add pX8_mem s5
  have hT : PolyMem (cT z (by omega)) (evalBaseBall zs).T := polyMem_mul hH hL
  have hM : PolyMem (cM z (by omega)) (evalBaseBall zs).M := by
    rw [show (evalBaseBall zs).M = pAdd (evalBaseBall zs).T (pLin zs 8 [(evalBaseBall zs).H, pX4, pX2, pX1]) from rfl]
    unfold cM pLin; dsimp only [List.zipIdx, List.foldl]
    have s0 := polyMem_add_nil (polyMem_scale (hz 8 (by omega)) hH)
    have s1 := polyMem_add s0 (polyMem_scale (hz 9 (by omega)) pX4_mem)
    have s2 := polyMem_add s1 (polyMem_scale (hz 10 (by omega)) pX2_mem)
    have s3 := polyMem_add s2 (polyMem_scale (hz 11 (by omega)) pX1_mem)
    simpa [add_assoc] using polyMem_add hT s3
  have hR : PolyMem (cR z (by omega)) (evalBaseBall zs).R := by
    rw [show (evalBaseBall zs).R = pAdd (evalBaseBall zs).H (pLin zs 12 [pX4, pX2, pX1]) from rfl]
    unfold cR pLin; dsimp only [List.zipIdx, List.foldl]
    have s0 := polyMem_add_nil (polyMem_scale (hz 12 (by omega)) pX4_mem)
    have s1 := polyMem_add s0 (polyMem_scale (hz 13 (by omega)) pX2_mem)
    have s2 := polyMem_add s1 (polyMem_scale (hz 14 (by omega)) pX1_mem)
    simpa [add_assoc] using polyMem_add hH s2
  have hN : PolyMem (cN z h18) (evalBaseBall zs).N := by
    rw [show (evalBaseBall zs).N = pLin zs 15 [(evalBaseBall zs).H, pX4, pX2, pX1] from rfl]
    unfold cN pLin; dsimp only [List.zipIdx, List.foldl]
    have s0 := polyMem_add_nil (polyMem_scale (hz 15 (by omega)) hH)
    have s1 := polyMem_add s0 (polyMem_scale (hz 16 (by omega)) pX4_mem)
    have s2 := polyMem_add s1 (polyMem_scale (hz 17 (by omega)) pX2_mem)
    have s3 := polyMem_add s2 (polyMem_scale (hz 18 (by omega)) pX1_mem)
    simpa [add_assoc] using s3
  exact ⟨hL, hH, hT, hM, hR, hN⟩

structure PolarMem {n : ℕ} (z : VecN n) (h23 : 23 < n) (pol : PolarBall) : Prop where
  base : BaseMem z (by omega) pol.base
  K : PolyMem (cK z (by omega)) pol.K
  A : PolyMem (cA z h23) pol.A
  B : PolyMem (cB z (by omega)) pol.B

theorem evalPolarBall_sound {n : ℕ} {z : VecN n} {zs : List B224} (h23 : 23 < n)
    (hzs : ∀ i : Fin n, (zs.getD i.val bZero).Mem (z i)) :
    PolarMem z h23 (evalPolarBall zs) := by
  have hz : ∀ (k : Nat) (hk : k < n), (zs.getD k bZero).Mem (z ⟨k, hk⟩) := fun k hk => hzs ⟨k, hk⟩
  have hb := evalBaseBall_sound (by omega) hzs
  have hK : PolyMem (cK z (by omega)) (evalPolarBall zs).K := by
    rw [show (evalPolarBall zs).K = pLin zs 19 [(evalBaseBall zs).H, pX4, pX2, pX1] from rfl]
    unfold cK pLin; dsimp only [List.zipIdx, List.foldl]
    have s0 := polyMem_add_nil (polyMem_scale (hz 19 (by omega)) hb.H)
    have s1 := polyMem_add s0 (polyMem_scale (hz 20 (by omega)) pX4_mem)
    have s2 := polyMem_add s1 (polyMem_scale (hz 21 (by omega)) pX2_mem)
    have s3 := polyMem_add s2 (polyMem_scale (hz 22 (by omega)) pX1_mem)
    simpa [add_assoc] using s3
  have hA : PolyMem (cA z h23) (evalPolarBall zs).A := by
    rw [show (evalPolarBall zs).A = pAdd (pSub (pMul (evalBaseBall zs).M (evalBaseBall zs).M) (pMul (evalBaseBall zs).N (evalBaseBall zs).N)) (pScale (zs.getD 23 bZero) (pSub (pMul (evalBaseBall zs).R (evalBaseBall zs).R) (pMul (evalPolarBall zs).K (evalPolarBall zs).K))) from rfl]
    unfold cA
    have h1 := polyMem_sub (polyMem_mul hb.M hb.M) (polyMem_mul hb.N hb.N)
    have h2 := polyMem_scale (hz 23 h23) (polyMem_sub (polyMem_mul hb.R hb.R) (polyMem_mul hK hK))
    simpa [sq] using polyMem_add h1 h2
  have hB : PolyMem (cB z (by omega)) (evalPolarBall zs).B :=
    polyMem_sub (polyMem_mul hb.M hb.R) (polyMem_mul hb.N hK)
  exact ⟨hb, hK, hA, hB⟩

structure C6Mem (z : VecN 31) (st : C6Ball) : Prop where
  base : BaseMem z (by omega) st.base
  P : PolyMem ((cM z (by omega) + cN z (by omega)) * (cM z (by omega) - cN z (by omega))) st.P
  F : PolyMem ((cM z (by omega) + cN z (by omega)) * (cM z (by omega) - cN z (by omega)) +
    C (z 20) * cT z (by omega) + C (z 21) * cH z (by omega) + C (z 22) * X ^ 4 + C (z 23) * X ^ 2 + C (z 24) * X) st.F
  G : PolyMem (cR z (by omega) + C (z 19)) st.G
  out : PolyMem (cubic6Poly z - X ^ 3) st.out

theorem evalC6Ball_sound {z : VecN 31} {zs : List B224}
    (hzs : ∀ i : Fin 31, (zs.getD i.val bZero).Mem (z i)) :
    C6Mem z (evalC6Ball zs) := by
  have hb := evalBaseBall_sound (by omega) hzs
  have hP := polyMem_mul (polyMem_add hb.M hb.N) (polyMem_sub hb.M hb.N)
  have hF : PolyMem ((cM z (by omega) + cN z (by omega)) * (cM z (by omega) - cN z (by omega)) +
      C (z 20) * cT z (by omega) + C (z 21) * cH z (by omega) + C (z 22) * X ^ 4 + C (z 23) * X ^ 2 + C (z 24) * X)
      (evalC6Ball zs).F := by
    rw [show (evalC6Ball zs).F = pAdd (pMul (pAdd (evalBaseBall zs).M (evalBaseBall zs).N) (pSub (evalBaseBall zs).M (evalBaseBall zs).N)) (pLin zs 20 [(evalBaseBall zs).T, (evalBaseBall zs).H, pX4, pX2, pX1]) from rfl]
    unfold pLin; dsimp only [List.zipIdx, List.foldl]
    have s0 := polyMem_add_nil (polyMem_scale (hzs 20) hb.T)
    have s1 := polyMem_add s0 (polyMem_scale (hzs 21) hb.H)
    have s2 := polyMem_add s1 (polyMem_scale (hzs 22) pX4_mem)
    have s3 := polyMem_add s2 (polyMem_scale (hzs 23) pX2_mem)
    have s4 := polyMem_add s3 (polyMem_scale (hzs 24) pX1_mem)
    simpa [add_assoc] using polyMem_add hP s4
  have hG : PolyMem (cR z (by omega) + C (z 19)) (evalC6Ball zs).G := by
    rw [show (evalC6Ball zs).G = pAdd (evalBaseBall zs).R (pScale (zs.getD 19 bZero) pP1) from rfl]
    simpa [mul_one] using polyMem_add hb.R (polyMem_scale (hzs 19) pP1_mem)
  have hout : PolyMem (cubic6Poly z - X ^ 3) (evalC6Ball zs).out := by
    rw [show (evalC6Ball zs).out = pSub (pAdd (pMul (evalC6Ball zs).F (evalC6Ball zs).G) (pLin zs 25 [(evalBaseBall zs).T, (evalBaseBall zs).H, pX4, pX2, pX1, pP1])) pX3 from rfl]
    unfold cubic6Poly pLin; dsimp only [List.zipIdx, List.foldl]
    have s0 := polyMem_add_nil (polyMem_scale (hzs 25) hb.T)
    have s1 := polyMem_add s0 (polyMem_scale (hzs 26) hb.H)
    have s2 := polyMem_add s1 (polyMem_scale (hzs 27) pX4_mem)
    have s3 := polyMem_add s2 (polyMem_scale (hzs 28) pX2_mem)
    have s4 := polyMem_add s3 (polyMem_scale (hzs 29) pX1_mem)
    have s5 := polyMem_add s4 (by simpa [mul_one] using polyMem_scale (hzs 30) pP1_mem)
    simpa [add_assoc] using polyMem_sub (polyMem_add (polyMem_mul hF hG) s5) pX3_mem
  exact ⟨hb, hP, hF, hG, hout⟩

structure C7Mem (z : VecN 43) (st : C7Ball) : Prop where
  pol : PolarMem z (by omega) st.pol
  F : PolyMem (cA z (by omega) + C (z 24) * cB z (by omega) + C (z 25) * cT z (by omega) +
    C (z 26) * cH z (by omega) + C (z 27) * X ^ 4 + C (z 28) * X ^ 2 + C (z 29) * X + C (z 30)) st.F
  G : PolyMem (cB z (by omega) + C (z 31) * cT z (by omega) + C (z 32) * cH z (by omega) +
    C (z 33) * X ^ 4 + C (z 34) * X ^ 2 + C (z 35) * X + C (z 36)) st.G
  out : PolyMem (cubic7Poly z - X ^ 3) st.out

set_option maxHeartbeats 800000 in
theorem evalC7Ball_sound {z : VecN 43} {zs : List B224}
    (hzs : ∀ i : Fin 43, (zs.getD i.val bZero).Mem (z i)) :
    C7Mem z (evalC7Ball zs) := by
  unfold evalC7Ball
  set pol := evalPolarBall zs
  have hp : PolarMem z (by omega) pol := evalPolarBall_sound (by omega) hzs
  set F := pAdd (pAdd pol.A (pScale (zs.getD 24 bZero) pol.B))
    (pLin zs 25 [pol.base.T, pol.base.H, pX4, pX2, pX1, pP1])
  set G := pAdd pol.B (pLin zs 31 [pol.base.T, pol.base.H, pX4, pX2, pX1, pP1])
  set out := pSub (pAdd (pMul F G) (pLin zs 37 [pol.base.T, pol.base.H, pX4, pX2, pX1, pP1])) pX3
  have hF : PolyMem (cA z (by omega) + C (z 24) * cB z (by omega) + C (z 25) * cT z (by omega) +
      C (z 26) * cH z (by omega) + C (z 27) * X ^ 4 + C (z 28) * X ^ 2 + C (z 29) * X + C (z 30)) F := by
    dsimp only [F, pLin, List.zipIdx, List.foldl]
    have s0 := polyMem_add_nil (polyMem_scale (hzs 25) hp.base.T)
    have s1 := polyMem_add s0 (polyMem_scale (hzs 26) hp.base.H)
    have s2 := polyMem_add s1 (polyMem_scale (hzs 27) pX4_mem)
    have s3 := polyMem_add s2 (polyMem_scale (hzs 28) pX2_mem)
    have s4 := polyMem_add s3 (polyMem_scale (hzs 29) pX1_mem)
    have s5 := polyMem_add s4 (by simpa [mul_one] using polyMem_scale (hzs 30) pP1_mem)
    simpa [add_assoc] using polyMem_add (polyMem_add hp.A (polyMem_scale (hzs 24) hp.B)) s5
  have hG : PolyMem (cB z (by omega) + C (z 31) * cT z (by omega) + C (z 32) * cH z (by omega) +
      C (z 33) * X ^ 4 + C (z 34) * X ^ 2 + C (z 35) * X + C (z 36)) G := by
    dsimp only [G, pLin, List.zipIdx, List.foldl]
    have s0 := polyMem_add_nil (polyMem_scale (hzs 31) hp.base.T)
    have s1 := polyMem_add s0 (polyMem_scale (hzs 32) hp.base.H)
    have s2 := polyMem_add s1 (polyMem_scale (hzs 33) pX4_mem)
    have s3 := polyMem_add s2 (polyMem_scale (hzs 34) pX2_mem)
    have s4 := polyMem_add s3 (polyMem_scale (hzs 35) pX1_mem)
    have s5 := polyMem_add s4 (by simpa [mul_one] using polyMem_scale (hzs 36) pP1_mem)
    simpa [add_assoc] using polyMem_add hp.B s5
  have hout : PolyMem (cubic7Poly z - X ^ 3) out := by
    dsimp only [out, cubic7Poly, pLin, List.zipIdx, List.foldl]
    have s0 := polyMem_add_nil (polyMem_scale (hzs 37) hp.base.T)
    have s1 := polyMem_add s0 (polyMem_scale (hzs 38) hp.base.H)
    have s2 := polyMem_add s1 (polyMem_scale (hzs 39) pX4_mem)
    have s3 := polyMem_add s2 (polyMem_scale (hzs 40) pX2_mem)
    have s4 := polyMem_add s3 (polyMem_scale (hzs 41) pX1_mem)
    have s5 := polyMem_add s4 (by simpa [mul_one] using polyMem_scale (hzs 42) pP1_mem)
    simpa [add_assoc] using polyMem_sub (polyMem_add (polyMem_mul hF hG) s5) pX3_mem
  exact ⟨hp, hF, hG, hout⟩

structure C8Mem (z : VecN 55) (st : C8Ball) : Prop where
  pol : PolarMem z (by omega) st.pol
  F0 : PolyMem (cA z (by omega) + C (z 24) * X + C (z 25) * X ^ 2 + C (z 26) * X ^ 4 +
    C (z 27) * cH z (by omega) + C (z 28) * cT z (by omega) + C (z 29) * cB z (by omega)) st.F0
  G0 : PolyMem (cB z (by omega) + C (z 30) * X + C (z 31) * X ^ 2 + C (z 32) * X ^ 4 +
    C (z 33) * cH z (by omega) + C (z 34) * cT z (by omega)) st.G0
  Z : PolyMem ((cA z (by omega) + C (z 24) * X + C (z 25) * X ^ 2 + C (z 26) * X ^ 4 +
    C (z 27) * cH z (by omega) + C (z 28) * cT z (by omega) + C (z 29) * cB z (by omega)) *
    (cB z (by omega) + C (z 30) * X + C (z 31) * X ^ 2 + C (z 32) * X ^ 4 +
    C (z 33) * cH z (by omega) + C (z 34) * cT z (by omega))) st.Z
  P0 : PolyMem ((cA z (by omega) + C (z 24) * X + C (z 25) * X ^ 2 + C (z 26) * X ^ 4 +
    C (z 27) * cH z (by omega) + C (z 28) * cT z (by omega) + C (z 29) * cB z (by omega)) *
    (cB z (by omega) + C (z 30) * X + C (z 31) * X ^ 2 + C (z 32) * X ^ 4 +
    C (z 33) * cH z (by omega) + C (z 34) * cT z (by omega)) +
    C (z 35) * X + C (z 36) * X ^ 2 + C (z 37) * X ^ 4 + C (z 38) * cH z (by omega) +
    C (z 39) * cT z (by omega) + C (z 40) * cB z (by omega) + C (z 41) * cA z (by omega)) st.P0
  Q0 : PolyMem (cT z (by omega) + C (z 42) * X + C (z 43) * X ^ 2 + C (z 44) * X ^ 4 +
    C (z 45) * cH z (by omega)) st.Q0
  out : PolyMem (cubic8Poly z - X ^ 3) st.out

set_option maxHeartbeats 800000 in
theorem evalC8Ball_sound {z : VecN 55} {zs : List B224}
    (hzs : ∀ i : Fin 55, (zs.getD i.val bZero).Mem (z i)) :
    C8Mem z (evalC8Ball zs) := by
  unfold evalC8Ball
  set pol := evalPolarBall zs
  have hp : PolarMem z (by omega) pol := evalPolarBall_sound (by omega) hzs
  set old := [pX1, pX2, pX4, pol.base.H, pol.base.T, pol.B, pol.A]
  set F0 := pAdd pol.A (pLin zs 24 (old.take 6))
  set G0 := pAdd pol.B (pLin zs 30 (old.take 5))
  set Z := pMul F0 G0
  set P0 := pAdd Z (pLin zs 35 old)
  set Q0 := pAdd pol.base.T (pLin zs 42 (old.take 4))
  set out := pSub (pAdd (pMul P0 Q0) (pLin zs 46 (old ++ [Z, pP1]))) pX3
  have hF0 : PolyMem (cA z (by omega) + C (z 24) * X + C (z 25) * X ^ 2 + C (z 26) * X ^ 4 +
      C (z 27) * cH z (by omega) + C (z 28) * cT z (by omega) + C (z 29) * cB z (by omega)) F0 := by
    dsimp only [F0, old, List.take, pLin, List.zipIdx, List.foldl]
    have s0 := polyMem_add_nil (polyMem_scale (hzs 24) pX1_mem)
    have s1 := polyMem_add s0 (polyMem_scale (hzs 25) pX2_mem)
    have s2 := polyMem_add s1 (polyMem_scale (hzs 26) pX4_mem)
    have s3 := polyMem_add s2 (polyMem_scale (hzs 27) hp.base.H)
    have s4 := polyMem_add s3 (polyMem_scale (hzs 28) hp.base.T)
    have s5 := polyMem_add s4 (polyMem_scale (hzs 29) hp.B)
    simpa [add_assoc] using polyMem_add hp.A s5
  have hG0 : PolyMem (cB z (by omega) + C (z 30) * X + C (z 31) * X ^ 2 + C (z 32) * X ^ 4 +
      C (z 33) * cH z (by omega) + C (z 34) * cT z (by omega)) G0 := by
    dsimp only [G0, old, List.take, pLin, List.zipIdx, List.foldl]
    have s0 := polyMem_add_nil (polyMem_scale (hzs 30) pX1_mem)
    have s1 := polyMem_add s0 (polyMem_scale (hzs 31) pX2_mem)
    have s2 := polyMem_add s1 (polyMem_scale (hzs 32) pX4_mem)
    have s3 := polyMem_add s2 (polyMem_scale (hzs 33) hp.base.H)
    have s4 := polyMem_add s3 (polyMem_scale (hzs 34) hp.base.T)
    simpa [add_assoc] using polyMem_add hp.B s4
  have hZ := polyMem_mul hF0 hG0
  have hP0 : PolyMem ((cA z (by omega) + C (z 24) * X + C (z 25) * X ^ 2 + C (z 26) * X ^ 4 +
      C (z 27) * cH z (by omega) + C (z 28) * cT z (by omega) + C (z 29) * cB z (by omega)) *
      (cB z (by omega) + C (z 30) * X + C (z 31) * X ^ 2 + C (z 32) * X ^ 4 +
      C (z 33) * cH z (by omega) + C (z 34) * cT z (by omega)) +
      C (z 35) * X + C (z 36) * X ^ 2 + C (z 37) * X ^ 4 + C (z 38) * cH z (by omega) +
      C (z 39) * cT z (by omega) + C (z 40) * cB z (by omega) + C (z 41) * cA z (by omega)) P0 := by
    dsimp only [P0, old, pLin, List.zipIdx, List.foldl]
    have s0 := polyMem_add_nil (polyMem_scale (hzs 35) pX1_mem)
    have s1 := polyMem_add s0 (polyMem_scale (hzs 36) pX2_mem)
    have s2 := polyMem_add s1 (polyMem_scale (hzs 37) pX4_mem)
    have s3 := polyMem_add s2 (polyMem_scale (hzs 38) hp.base.H)
    have s4 := polyMem_add s3 (polyMem_scale (hzs 39) hp.base.T)
    have s5 := polyMem_add s4 (polyMem_scale (hzs 40) hp.B)
    have s6 := polyMem_add s5 (polyMem_scale (hzs 41) hp.A)
    simpa [add_assoc] using polyMem_add hZ s6
  have hQ0 : PolyMem (cT z (by omega) + C (z 42) * X + C (z 43) * X ^ 2 + C (z 44) * X ^ 4 +
      C (z 45) * cH z (by omega)) Q0 := by
    dsimp only [Q0, old, List.take, pLin, List.zipIdx, List.foldl]
    have s0 := polyMem_add_nil (polyMem_scale (hzs 42) pX1_mem)
    have s1 := polyMem_add s0 (polyMem_scale (hzs 43) pX2_mem)
    have s2 := polyMem_add s1 (polyMem_scale (hzs 44) pX4_mem)
    have s3 := polyMem_add s2 (polyMem_scale (hzs 45) hp.base.H)
    simpa [add_assoc] using polyMem_add hp.base.T s3
  have hout : PolyMem (cubic8Poly z - X ^ 3) out := by
    dsimp only [out, cubic8Poly, old, List.append, pLin, List.zipIdx, List.foldl]
    have s0 := polyMem_add_nil (polyMem_scale (hzs 46) pX1_mem)
    have s1 := polyMem_add s0 (polyMem_scale (hzs 47) pX2_mem)
    have s2 := polyMem_add s1 (polyMem_scale (hzs 48) pX4_mem)
    have s3 := polyMem_add s2 (polyMem_scale (hzs 49) hp.base.H)
    have s4 := polyMem_add s3 (polyMem_scale (hzs 50) hp.base.T)
    have s5 := polyMem_add s4 (polyMem_scale (hzs 51) hp.B)
    have s6 := polyMem_add s5 (polyMem_scale (hzs 52) hp.A)
    have s7 := polyMem_add s6 (polyMem_scale (hzs 53) hZ)
    have s8 := polyMem_add s7 (by simpa [mul_one] using polyMem_scale (hzs 54) pP1_mem)
    simpa [add_assoc] using polyMem_sub (polyMem_add (polyMem_mul hP0 hQ0) s8) pX3_mem
  exact ⟨hp, hF0, hG0, hZ, hP0, hQ0, hout⟩

/-! ### 9. Exact Jacobian Column Soundness via `PolyDiffAt` -/

private lemma polyDiff_C_coord_mul {n : ℕ} (z : VecN n) (i : Fin n)
    {F : VecN n → ℝ[X]} {dF : Fin n → ℝ[X]} (hF : PolyDiffAt n F z dF) :
    PolyDiffAt n (fun w => C (w i) * F w) z
      (fun k => (if k = i then (1 : ℝ[X]) else 0) * F z + C (z i) * dF k) :=
  polyDiffAt_mul (polyDiffAt_coord i z) hF

private lemma polyDiff_C_coord_const {n : ℕ} (z : VecN n) (i : Fin n) (Q : ℝ[X]) :
    PolyDiffAt n (fun w => C (w i) * Q) z (fun k => if k = i then Q else 0) := by
  have h := polyDiffAt_mul (polyDiffAt_coord i z) (polyDiffAt_const Q z)
  convert h using 1
  ext k; split_ifs <;> simp

private lemma dBase_sound {n : ℕ} {z : VecN n} {zs : List B224} {b : BaseBall}
    (h18 : 18 < n) (hzs : ∀ i : Fin n, (zs.getD i.val bZero).Mem (z i))
    (hb : BaseMem z h18 b) :
    ∃ dL dH dT dM dR dN : Fin n → ℝ[X],
      PolyDiffAt n (fun w => cL w (by omega) (by omega)) z dL ∧
      PolyDiffAt n (fun w => cH w (by omega)) z dH ∧
      PolyDiffAt n (fun w => cT w (by omega)) z dT ∧
      PolyDiffAt n (fun w => cM w (by omega)) z dM ∧
      PolyDiffAt n (fun w => cR w (by omega)) z dR ∧
      PolyDiffAt n (fun w => cN w h18) z dN ∧
      (∀ k, PolyMem (dL k) (dBaseBall zs b k.val).1) ∧
      (∀ k, PolyMem (dH k) (dBaseBall zs b k.val).2.1) ∧
      (∀ k, PolyMem (dT k) (dBaseBall zs b k.val).2.2.1) ∧
      (∀ k, PolyMem (dM k) (dBaseBall zs b k.val).2.2.2.1) ∧
      (∀ k, PolyMem (dR k) (dBaseBall zs b k.val).2.2.2.2.1) ∧
      (∀ k, PolyMem (dN k) (dBaseBall zs b k.val).2.2.2.2.2) := by
  have hz : ∀ (j : Nat) (hj : j < n), (zs.getD j bZero).Mem (z ⟨j, hj⟩) := fun j hj => hzs ⟨j, hj⟩
  let dL : Fin n → ℝ[X] := fun k => match k.val with | 0 => X ^ 2 | 1 => X | _ => 0
  have hdL : PolyDiffAt n (fun w => cL w (by omega) (by omega)) z dL := by
    have h0 := polyDiffAt_add (polyDiffAt_add (polyDiffAt_const (X ^ 4) z)
      (polyDiff_C_coord_const z ⟨0, by omega⟩ (X ^ 2)))
      (polyDiff_C_coord_const z ⟨1, by omega⟩ X)
    unfold cL; convert h0 using 1; ext k; dsimp only [dL]
    cases hk : k.val with
    | zero =>
      have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
      simp [hk0]
    | succ m => cases m with
      | zero =>
        have hk1 : k = ⟨1, by omega⟩ := Fin.ext hk
        simp [hk1]
      | succ _ =>
        have hk0 : k ≠ ⟨0, by omega⟩ := fun h => by rw [h] at hk; simp at hk
        have hk1 : k ≠ ⟨1, by omega⟩ := fun h => by rw [h] at hk; simp at hk
        simp [hk0, hk1]
  have hdL_m : ∀ k, PolyMem (dL k) (dBaseBall zs b k.val).1 := fun k => by
    unfold dBaseBall; dsimp only [dL]
    cases k.val with
    | zero => exact pX2_mem
    | succ m => cases m with | zero => exact pX1_mem | succ _ => exact polyMem_zero
  let dH : Fin n → ℝ[X] := fun k => match k.val with
    | 2 => X ^ 6 | 3 => X ^ 5 | 4 => X ^ 4 | 5 => X ^ 3 | 6 => X ^ 2 | 7 => X | _ => 0
  have hdH : PolyDiffAt n (fun w => cH w (by omega)) z dH := by
    have h0 := polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add
      (polyDiffAt_add (polyDiffAt_const (X ^ 8) z)
        (polyDiff_C_coord_const z ⟨2, by omega⟩ (X ^ 6)))
        (polyDiff_C_coord_const z ⟨3, by omega⟩ (X ^ 5)))
        (polyDiff_C_coord_const z ⟨4, by omega⟩ (X ^ 4)))
        (polyDiff_C_coord_const z ⟨5, by omega⟩ (X ^ 3)))
        (polyDiff_C_coord_const z ⟨6, by omega⟩ (X ^ 2)))
        (polyDiff_C_coord_const z ⟨7, by omega⟩ X)
    unfold cH; convert h0 using 1; ext k; dsimp only [dH]
    by_cases h2 : k.val = 2
    · simp [Fin.ext_iff, h2]
    by_cases h3 : k.val = 3
    · simp [Fin.ext_iff, h3]
    by_cases h4 : k.val = 4
    · simp [Fin.ext_iff, h4]
    by_cases h5 : k.val = 5
    · simp [Fin.ext_iff, h5]
    by_cases h6 : k.val = 6
    · simp [Fin.ext_iff, h6]
    by_cases h7 : k.val = 7
    · simp [Fin.ext_iff, h7]
    · rcases k with ⟨kv, hkv⟩; dsimp only at *
      match kv, h2, h3, h4, h5, h6, h7 with
      | 0, _, _, _, _, _, _ => simp [Fin.ext_iff]
      | 1, _, _, _, _, _, _ => simp [Fin.ext_iff]
      | _ + 8, _, _, _, _, _, _ => simp [Fin.ext_iff]
  have hdH_m : ∀ k, PolyMem (dH k) (dBaseBall zs b k.val).2.1 := fun k => by
    unfold dBaseBall; dsimp only [dH]
    rcases k with ⟨kv, hkv⟩; dsimp only
    match kv with
    | 0 => exact polyMem_zero | 1 => exact polyMem_zero
    | 2 => exact pX6_mem | 3 => exact pX5_mem | 4 => exact pX4_mem
    | 5 => exact pX3_mem | 6 => exact pX2_mem | 7 => exact pX1_mem
    | _ + 8 => exact polyMem_zero
  let dT : Fin n → ℝ[X] := fun k => dH k * cL z (by omega) (by omega) + cH z (by omega) * dL k
  have hdT : PolyDiffAt n (fun w => cT w (by omega)) z dT := polyDiffAt_mul hdH hdL
  have hdT_m : ∀ k, PolyMem (dT k) (dBaseBall zs b k.val).2.2.1 := fun k =>
    polyMem_add (polyMem_mul (hdH_m k) hb.L) (polyMem_mul hb.H (hdL_m k))
  let dM : Fin n → ℝ[X] := fun k =>
    let dM0 := dT k + C (z ⟨8, by omega⟩) * dH k
    if 8 ≤ k.val ∧ k.val < 12 then dM0 +
      (match k.val - 8 with | 0 => cH z (by omega) | 1 => X ^ 4 | 2 => X ^ 2 | _ => X) else dM0
  have hdM : PolyDiffAt n (fun w => cM w (by omega)) z dM := by
    have h0 := polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add hdT
      (polyDiff_C_coord_mul z ⟨8, by omega⟩ hdH))
      (polyDiff_C_coord_const z ⟨9, by omega⟩ (X ^ 4)))
      (polyDiff_C_coord_const z ⟨10, by omega⟩ (X ^ 2)))
      (polyDiff_C_coord_const z ⟨11, by omega⟩ X)
    unfold cM; convert h0 using 1; ext k; dsimp only [dM]
    by_cases h8 : k.val = 8
    · simp [Fin.ext_iff, h8]; ring
    by_cases h9 : k.val = 9
    · simp [Fin.ext_iff, h9]
    by_cases h10 : k.val = 10
    · simp [Fin.ext_iff, h10]
    by_cases h11 : k.val = 11
    · simp [Fin.ext_iff, h11]
    · have hnot : ¬(8 ≤ k.val ∧ k.val < 12) := by omega
      simp [Fin.ext_iff, hnot, h8, h9, h10, h11]
  have hdM_m : ∀ k, PolyMem (dM k) (dBaseBall zs b k.val).2.2.2.1 := fun k => by
    unfold dBaseBall; dsimp only [dM]
    have h0 := polyMem_add (hdT_m k) (polyMem_scale (hz 8 (by omega)) (hdH_m k))
    by_cases hk : 8 ≤ k.val ∧ k.val < 12
    · simp only [hk, decide_true, Bool.and_self, ite_true]
      have : k.val = 8 ∨ k.val = 9 ∨ k.val = 10 ∨ k.val = 11 := by omega
      rcases this with h | h | h | h <;> rw [h] at h0 ⊢ <;> dsimp
      · exact polyMem_add h0 hb.H
      · exact polyMem_add h0 pX4_mem
      · exact polyMem_add h0 pX2_mem
      · exact polyMem_add h0 pX1_mem
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hk)]; exact h0
  let dR : Fin n → ℝ[X] := fun k =>
    if 12 ≤ k.val ∧ k.val < 15 then dH k +
      (match k.val - 12 with | 0 => X ^ 4 | 1 => X ^ 2 | _ => X) else dH k
  have hdR : PolyDiffAt n (fun w => cR w (by omega)) z dR := by
    have h0 := polyDiffAt_add (polyDiffAt_add (polyDiffAt_add hdH
      (polyDiff_C_coord_const z ⟨12, by omega⟩ (X ^ 4)))
      (polyDiff_C_coord_const z ⟨13, by omega⟩ (X ^ 2)))
      (polyDiff_C_coord_const z ⟨14, by omega⟩ X)
    unfold cR; convert h0 using 1; ext k; dsimp only [dR]
    by_cases h12 : k.val = 12
    · simp [Fin.ext_iff, h12]
    by_cases h13 : k.val = 13
    · simp [Fin.ext_iff, h13]
    by_cases h14 : k.val = 14
    · simp [Fin.ext_iff, h14]
    · have hnot : ¬(12 ≤ k.val ∧ k.val < 15) := by omega
      simp [Fin.ext_iff, hnot, h12, h13, h14]
  have hdR_m : ∀ k, PolyMem (dR k) (dBaseBall zs b k.val).2.2.2.2.1 := fun k => by
    unfold dBaseBall; dsimp only [dR]
    by_cases hk : 12 ≤ k.val ∧ k.val < 15
    · simp only [hk, decide_true, Bool.and_self, ite_true]
      have : k.val = 12 ∨ k.val = 13 ∨ k.val = 14 := by omega
      have h0 := hdH_m k
      rcases this with h | h | h <;> rw [h] at h0 ⊢ <;> dsimp
      · exact polyMem_add h0 pX4_mem
      · exact polyMem_add h0 pX2_mem
      · exact polyMem_add h0 pX1_mem
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hk)]; exact hdH_m k
  let dN : Fin n → ℝ[X] := fun k =>
    let dN0 := C (z ⟨15, by omega⟩) * dH k
    if 15 ≤ k.val ∧ k.val < 19 then dN0 +
      (match k.val - 15 with | 0 => cH z (by omega) | 1 => X ^ 4 | 2 => X ^ 2 | _ => X) else dN0
  have hdN : PolyDiffAt n (fun w => cN w h18) z dN := by
    have h0 := polyDiffAt_add (polyDiffAt_add (polyDiffAt_add
      (polyDiff_C_coord_mul z ⟨15, by omega⟩ hdH)
      (polyDiff_C_coord_const z ⟨16, by omega⟩ (X ^ 4)))
      (polyDiff_C_coord_const z ⟨17, by omega⟩ (X ^ 2)))
      (polyDiff_C_coord_const z ⟨18, by omega⟩ X)
    unfold cN; convert h0 using 1; ext k; dsimp only [dN]
    by_cases h15 : k.val = 15
    · simp [Fin.ext_iff, h15]; ring
    by_cases h16 : k.val = 16
    · simp [Fin.ext_iff, h16]
    by_cases h17 : k.val = 17
    · simp [Fin.ext_iff, h17]
    by_cases h18k : k.val = 18
    · simp [Fin.ext_iff, h18k]
    · have hnot : ¬(15 ≤ k.val ∧ k.val < 19) := by omega
      simp [Fin.ext_iff, hnot, h15, h16, h17, h18k]
  have hdN_m : ∀ k, PolyMem (dN k) (dBaseBall zs b k.val).2.2.2.2.2 := fun k => by
    unfold dBaseBall; dsimp only [dN]
    have h0 := polyMem_scale (hz 15 (by omega)) (hdH_m k)
    by_cases hk : 15 ≤ k.val ∧ k.val < 19
    · simp only [hk, decide_true, Bool.and_self, ite_true]
      have : k.val = 15 ∨ k.val = 16 ∨ k.val = 17 ∨ k.val = 18 := by omega
      rcases this with h | h | h | h <;> rw [h] at h0 ⊢ <;> dsimp
      · exact polyMem_add h0 hb.H
      · exact polyMem_add h0 pX4_mem
      · exact polyMem_add h0 pX2_mem
      · exact polyMem_add h0 pX1_mem
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hk)]; exact h0
  exact ⟨dL, dH, dT, dM, dR, dN, hdL, hdH, hdT, hdM, hdR, hdN, hdL_m, hdH_m, hdT_m, hdM_m, hdR_m, hdN_m⟩

private lemma dPolar_sound {n : ℕ} {z : VecN n} {zs : List B224} {pol : PolarBall}
    (h23 : 23 < n) (hzs : ∀ i : Fin n, (zs.getD i.val bZero).Mem (z i))
    (hpol : PolarMem z h23 pol) :
    ∃ dH dT dK dA dB : Fin n → ℝ[X],
      PolyDiffAt n (fun w => cH w (by omega)) z dH ∧
      PolyDiffAt n (fun w => cT w (by omega)) z dT ∧
      PolyDiffAt n (fun w => cK w (by omega)) z dK ∧
      PolyDiffAt n (fun w => cA w h23) z dA ∧
      PolyDiffAt n (fun w => cB w (by omega)) z dB ∧
      (∀ k, PolyMem (dH k) (dPolarBall zs pol k.val).1) ∧
      (∀ k, PolyMem (dT k) (dPolarBall zs pol k.val).2.1) ∧
      (∀ k, PolyMem (dK k) (dPolarBall zs pol k.val).2.2.1) ∧
      (∀ k, PolyMem (dA k) (dPolarBall zs pol k.val).2.2.2.1) ∧
      (∀ k, PolyMem (dB k) (dPolarBall zs pol k.val).2.2.2.2) := by
  have hz : ∀ (j : Nat) (hj : j < n), (zs.getD j bZero).Mem (z ⟨j, hj⟩) := fun j hj => hzs ⟨j, hj⟩
  obtain ⟨_, dH, dT, dM, dR, dN, _, hdH, hdT, hdM, hdR, hdN, _, hdH_m, hdT_m, hdM_m, hdR_m, hdN_m⟩ :=
    dBase_sound (by omega) hzs hpol.base
  let dK : Fin n → ℝ[X] := fun k =>
    let dK0 := C (z ⟨19, by omega⟩) * dH k
    if 19 ≤ k.val ∧ k.val < 23 then dK0 +
      (match k.val - 19 with | 0 => cH z (by omega) | 1 => X ^ 4 | 2 => X ^ 2 | _ => X) else dK0
  have hdK : PolyDiffAt n (fun w => cK w (by omega)) z dK := by
    have h0 := polyDiffAt_add (polyDiffAt_add (polyDiffAt_add
      (polyDiff_C_coord_mul z ⟨19, by omega⟩ hdH)
      (polyDiff_C_coord_const z ⟨20, by omega⟩ (X ^ 4)))
      (polyDiff_C_coord_const z ⟨21, by omega⟩ (X ^ 2)))
      (polyDiff_C_coord_const z ⟨22, by omega⟩ X)
    unfold cK; convert h0 using 1; ext k; dsimp only [dK]
    by_cases h19 : k.val = 19
    · simp [Fin.ext_iff, h19]; ring
    by_cases h20 : k.val = 20
    · simp [Fin.ext_iff, h20]
    by_cases h21 : k.val = 21
    · simp [Fin.ext_iff, h21]
    by_cases h22 : k.val = 22
    · simp [Fin.ext_iff, h22]
    · have hnot : ¬(19 ≤ k.val ∧ k.val < 23) := by omega
      simp [Fin.ext_iff, hnot, h19, h20, h21, h22]
  have hdK_m : ∀ k, PolyMem (dK k) (dPolarBall zs pol k.val).2.2.1 := fun k => by
    unfold dPolarBall; dsimp only [dK]
    have h0 := polyMem_scale (hz 19 (by omega)) (hdH_m k)
    by_cases hk : 19 ≤ k.val ∧ k.val < 23
    · simp only [hk, decide_true, Bool.and_self, ite_true]
      have : k.val = 19 ∨ k.val = 20 ∨ k.val = 21 ∨ k.val = 22 := by omega
      rcases this with h | h | h | h <;> rw [h] at h0 ⊢ <;> dsimp
      · exact polyMem_add h0 hpol.base.H
      · exact polyMem_add h0 pX4_mem
      · exact polyMem_add h0 pX2_mem
      · exact polyMem_add h0 pX1_mem
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hk)]; exact h0
  let dA : Fin n → ℝ[X] := fun k =>
    let dA1 := (C 2 * (cM z (by omega) * dM k) - C 2 * (cN z (by omega) * dN k)) +
      C (z ⟨23, h23⟩) * (C 2 * (cR z (by omega) * dR k) - C 2 * (cK z (by omega) * dK k))
    if k.val = 23 then dA1 + (cR z (by omega) * cR z (by omega) - cK z (by omega) * cK z (by omega)) else dA1
  have hdA : PolyDiffAt n (fun w => cA w h23) z dA := by
    have hM2 : PolyDiffAt n (fun w => cM w (by omega) ^ 2) z (fun k => C 2 * (cM z (by omega) * dM k)) := by
      have h := polyDiffAt_mul hdM hdM
      simpa [sq] using (by convert h using 1; ext k; simp [C_ofNat]; ring)
    have hN2 : PolyDiffAt n (fun w => cN w (by omega) ^ 2) z (fun k => C 2 * (cN z (by omega) * dN k)) := by
      have h := polyDiffAt_mul hdN hdN
      simpa [sq] using (by convert h using 1; ext k; simp [C_ofNat]; ring)
    have hR2 : PolyDiffAt n (fun w => cR w (by omega) ^ 2) z (fun k => C 2 * (cR z (by omega) * dR k)) := by
      have h := polyDiffAt_mul hdR hdR
      simpa [sq] using (by convert h using 1; ext k; simp [C_ofNat]; ring)
    have hK2 : PolyDiffAt n (fun w => cK w (by omega) ^ 2) z (fun k => C 2 * (cK z (by omega) * dK k)) := by
      have h := polyDiffAt_mul hdK hdK
      simpa [sq] using (by convert h using 1; ext k; simp [C_ofNat]; ring)
    have h0 := polyDiffAt_add (polyDiffAt_sub hM2 hN2)
      (polyDiff_C_coord_mul z ⟨23, h23⟩ (polyDiffAt_sub hR2 hK2))
    unfold cA; convert h0 using 1; ext k; dsimp only [dA]
    by_cases h23k : k.val = 23
    · simp [Fin.ext_iff, h23k, sq]; ring
    · simp [Fin.ext_iff, h23k]
  have hdA_m : ∀ k, PolyMem (dA k) (dPolarBall zs pol k.val).2.2.2.1 := fun k => by
    unfold dPolarBall; dsimp only [dA]
    have h1 := polyMem_add
      (polyMem_sub (polyMem_scale bTwo_mem (polyMem_mul hpol.base.M (hdM_m k)))
        (polyMem_scale bTwo_mem (polyMem_mul hpol.base.N (hdN_m k))))
      (polyMem_scale (hz 23 h23) (polyMem_sub
        (polyMem_scale bTwo_mem (polyMem_mul hpol.base.R (hdR_m k)))
        (polyMem_scale bTwo_mem (polyMem_mul hpol.K (hdK_m k)))))
    by_cases h23k : k.val = 23
    · simp only [h23k, beq_iff_eq, ite_true] at h1 ⊢
      exact polyMem_add h1 (polyMem_sub (polyMem_mul hpol.base.R hpol.base.R) (polyMem_mul hpol.K hpol.K))
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h23k), ite_eq_right_iff.mpr (fun h => by simp [h23k] at h)]; exact h1
  let dB : Fin n → ℝ[X] := fun k =>
    (dM k * cR z (by omega) + cM z (by omega) * dR k) - (dN k * cK z (by omega) + cN z (by omega) * dK k)
  have hdB : PolyDiffAt n (fun w => cB w (by omega)) z dB :=
    polyDiffAt_sub (polyDiffAt_mul hdM hdR) (polyDiffAt_mul hdN hdK)
  have hdB_m : ∀ k, PolyMem (dB k) (dPolarBall zs pol k.val).2.2.2.2 := fun k =>
    polyMem_sub (polyMem_add (polyMem_mul (hdM_m k) hpol.base.R) (polyMem_mul hpol.base.M (hdR_m k)))
      (polyMem_add (polyMem_mul (hdN_m k) hpol.K) (polyMem_mul hpol.base.N (hdK_m k)))
  exact ⟨dH, dT, dK, dA, dB, hdH, hdT, hdK, hdA, hdB, hdH_m, hdT_m, hdK_m, hdA_m, hdB_m⟩

theorem evalC6JacCol_sound {z : VecN 31} {zs : List B224} {st : C6Ball}
    (hzs : ∀ i : Fin 31, (zs.getD i.val bZero).Mem (z i)) (hst : C6Mem z st)
    (k p : Fin 31) :
    (pGet (evalC6JacCol zs st k.val) p.val).Mem ((fderiv ℝ cubic6Map z (Pi.single k 1)) p) := by
  obtain ⟨_, dH, dT, dM, dR, dN, _, hdH, hdT, hdM, hdR, hdN, _, hdH_m, hdT_m, hdM_m, hdR_m, hdN_m⟩ :=
    dBase_sound (by omega) hzs hst.base
  let dP : Fin 31 → ℝ[X] := fun j =>
    (dM j + dN j) * (cM z (by omega) - cN z (by omega)) + (cM z (by omega) + cN z (by omega)) * (dM j - dN j)
  have hdP : PolyDiffAt 31 (fun w => (cM w (by omega) + cN w (by omega)) * (cM w (by omega) - cN w (by omega))) z dP :=
    polyDiffAt_mul (polyDiffAt_add hdM hdN) (polyDiffAt_sub hdM hdN)
  let dF : Fin 31 → ℝ[X] := fun j =>
    let dF0 := dP j + (C (z 20) * dT j + C (z 21) * dH j)
    if 20 ≤ j.val ∧ j.val < 25 then dF0 +
      (match j.val - 20 with | 0 => cT z (by omega) | 1 => cH z (by omega) | 2 => X ^ 4 | 3 => X ^ 2 | _ => X) else dF0
  have hdF : PolyDiffAt 31 (fun w => (cM w (by omega) + cN w (by omega)) * (cM w (by omega) - cN w (by omega)) +
      C (w 20) * cT w (by omega) + C (w 21) * cH w (by omega) +
      C (w 22) * X ^ 4 + C (w 23) * X ^ 2 + C (w 24) * X) z dF := by
    have h0 := polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add hdP
      (polyDiff_C_coord_mul z 20 hdT)) (polyDiff_C_coord_mul z 21 hdH))
      (polyDiff_C_coord_const z 22 (X ^ 4))) (polyDiff_C_coord_const z 23 (X ^ 2)))
      (polyDiff_C_coord_const z 24 X)
    convert h0 using 1; ext j; dsimp only [dF]; fin_cases j <;> simp <;> ring
  let dG : Fin 31 → ℝ[X] := fun j => if j.val = 19 then dR j + 1 else dR j
  have hdG : PolyDiffAt 31 (fun w => cR w (by omega) + C (w 19)) z dG := by
    have h0 := polyDiffAt_add hdR (polyDiffAt_coord 19 z)
    convert h0 using 1; ext j; dsimp only [dG]; fin_cases j <;> simp
  let dY : Fin 31 → ℝ[X] := fun j =>
    let dY0 := (dF j * (cR z (by omega) + C (z 19)) +
      ((cM z (by omega) + cN z (by omega)) * (cM z (by omega) - cN z (by omega)) +
        C (z 20) * cT z (by omega) + C (z 21) * cH z (by omega) +
        C (z 22) * X ^ 4 + C (z 23) * X ^ 2 + C (z 24) * X) * dG j) +
      (C (z 25) * dT j + C (z 26) * dH j)
    if 25 ≤ j.val ∧ j.val < 31 then dY0 +
      (match j.val - 25 with | 0 => cT z (by omega) | 1 => cH z (by omega) | 2 => X ^ 4 | 3 => X ^ 2 | 4 => X | _ => 1) else dY0
  have hdY : PolyDiffAt 31 (fun w => cubic6Poly w - X ^ 3) z dY := by
    have h0 := polyDiffAt_sub (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add
      (polyDiffAt_add (polyDiffAt_add (polyDiffAt_mul hdF hdG)
        (polyDiff_C_coord_mul z 25 hdT)) (polyDiff_C_coord_mul z 26 hdH))
        (polyDiff_C_coord_const z 27 (X ^ 4))) (polyDiff_C_coord_const z 28 (X ^ 2)))
        (polyDiff_C_coord_const z 29 X)) (polyDiffAt_coord 30 z)) (polyDiffAt_const (X ^ 3) z)
    unfold cubic6Poly; convert h0 using 1; ext j; dsimp only [dY]; fin_cases j <;> simp <;> ring
  have hderiv : (fderiv ℝ cubic6Map z (Pi.single k 1)) p = (dY k).coeff p.val :=
    by have h := fderiv_single_of_polyDiffAt hdY (fun i => i.val) (fun _ => 0) k p; simp only [sub_zero] at h; exact h
  rw [hderiv, pGet_getD]
  unfold evalC6JacCol
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range p.isLt]
  simp only [Option.map_some, Option.getD_some]
  set db := dBaseBall zs st.base k.val
  set dP_b := pAdd (pMul (pAdd db.2.2.2.1 db.2.2.2.2.2) (pSub st.base.M st.base.N))
    (pMul (pAdd st.base.M st.base.N) (pSub db.2.2.2.1 db.2.2.2.2.2))
  set dF0_b := pAdd dP_b (pAdd (pScale (zs.getD 20 bZero) db.2.2.1) (pScale (zs.getD 21 bZero) db.2.1))
  set dF_b := if (decide (20 ≤ k.val) && decide (k.val < 25)) = true then
    pAdd dF0_b ([st.base.T, st.base.H, pX4, pX2, pX1].getD (k.val - 20) []) else dF0_b
  set dG_b := if (k.val == 19) = true then pAdd db.2.2.2.2.1 pP1 else db.2.2.2.2.1
  set dY0_b := pAdd (pAdd (pMul dF_b st.G) (pMul st.F dG_b))
    (pAdd (pScale (zs.getD 25 bZero) db.2.2.1) (pScale (zs.getD 26 bZero) db.2.1))
  set dY_b := if (decide (25 ≤ k.val) && decide (k.val < 31)) = true then
    pAdd dY0_b ([st.base.T, st.base.H, pX4, pX2, pX1, pP1].getD (k.val - 25) []) else dY0_b
  have hdP_m : PolyMem ((dM k + dN k) * (cM z (by omega) - cN z (by omega)) + (cM z (by omega) + cN z (by omega)) * (dM k - dN k)) dP_b :=
    polyMem_add (polyMem_mul (polyMem_add (hdM_m k) (hdN_m k)) (polyMem_sub hst.base.M hst.base.N))
      (polyMem_mul (polyMem_add hst.base.M hst.base.N) (polyMem_sub (hdM_m k) (hdN_m k)))
  have hdF_m : PolyMem (dF k) dF_b := by
    dsimp only [dF, dF_b, dF0_b]
    have h0 := polyMem_add hdP_m (polyMem_add (polyMem_scale (hzs 20) (hdT_m k)) (polyMem_scale (hzs 21) (hdH_m k)))
    by_cases hk : 20 ≤ k.val ∧ k.val < 25
    · simp only [hk, decide_true, Bool.and_self, ite_true]
      have hidx : ∀ j < 5, PolyMem (match j with | 0 => cT z (by omega) | 1 => cH z (by omega) | 2 => X ^ 4 | 3 => X ^ 2 | _ => X) ([st.base.T, st.base.H, pX4, pX2, pX1].getD j []) := by
        intro j hj; interval_cases j
        · exact hst.base.T
        · exact hst.base.H
        · exact pX4_mem
        · exact pX2_mem
        · exact pX1_mem
      exact polyMem_add h0 (hidx (k.val - 20) (by omega))
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hk)]; exact h0
  have hdG_m : PolyMem (dG k) dG_b := by
    dsimp only [dG, dG_b]
    by_cases hk : k.val = 19
    · have h0 := hdR_m k; simp only [hk, beq_iff_eq, ite_true]; exact polyMem_add h0 pP1_mem
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => by simp only [beq_iff_eq] at h; exact absurd h hk)]; exact hdR_m k
  have hdY_m : PolyMem (dY k) dY_b := by
    dsimp only [dY, dY_b, dY0_b]
    have h0 := polyMem_add (polyMem_add (polyMem_mul hdF_m hst.G) (polyMem_mul hst.F hdG_m))
      (polyMem_add (polyMem_scale (hzs 25) (hdT_m k)) (polyMem_scale (hzs 26) (hdH_m k)))
    by_cases hk : 25 ≤ k.val ∧ k.val < 31
    · simp only [hk, decide_true, Bool.and_self, ite_true]
      have hidx : ∀ j < 6, PolyMem (match j with | 0 => cT z (by omega) | 1 => cH z (by omega) | 2 => X ^ 4 | 3 => X ^ 2 | 4 => X | _ => (1 : ℝ[X])) ([st.base.T, st.base.H, pX4, pX2, pX1, pP1].getD j []) := by
        intro j hj; interval_cases j
        · exact hst.base.T
        · exact hst.base.H
        · exact pX4_mem
        · exact pX2_mem
        · exact pX1_mem
        · exact pP1_mem
      exact polyMem_add h0 (hidx (k.val - 25) (by omega))
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hk)]; exact h0
  exact hdY_m p.val

set_option maxHeartbeats 800000 in
theorem evalC7JacCol_sound {z : VecN 43} {zs : List B224} {st : C7Ball}
    (hzs : ∀ i : Fin 43, (zs.getD i.val bZero).Mem (z i)) (hst : C7Mem z st)
    (k p : Fin 43) :
    (pGet (evalC7JacCol zs st k.val) p.val).Mem ((fderiv ℝ cubic7Map z (Pi.single k 1)) p) := by
  obtain ⟨dH, dT, _, dA, dB, hdH, hdT, _, hdA, hdB, hdH_m, hdT_m, _, hdA_m, hdB_m⟩ :=
    dPolar_sound (by omega) hzs hst.pol
  let dF : Fin 43 → ℝ[X] := fun j =>
    let dF0 := (dA j + C (z 24) * dB j) + (C (z 25) * dT j + C (z 26) * dH j)
    let dF1 := if j.val = 24 then dF0 + cB z (by omega) else dF0
    if 25 ≤ j.val ∧ j.val < 31 then dF1 +
      (match j.val - 25 with | 0 => cT z (by omega) | 1 => cH z (by omega) | 2 => X ^ 4 | 3 => X ^ 2 | 4 => X | _ => 1) else dF1
  have hdF : PolyDiffAt 43 (fun w => cA w (by omega) + C (w 24) * cB w (by omega) +
      C (w 25) * cT w (by omega) + C (w 26) * cH w (by omega) + C (w 27) * X ^ 4 +
      C (w 28) * X ^ 2 + C (w 29) * X + C (w 30)) z dF := by
    have h0 := polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add
      (polyDiffAt_add (polyDiffAt_add hdA (polyDiff_C_coord_mul z 24 hdB))
        (polyDiff_C_coord_mul z 25 hdT)) (polyDiff_C_coord_mul z 26 hdH))
        (polyDiff_C_coord_const z 27 (X ^ 4))) (polyDiff_C_coord_const z 28 (X ^ 2)))
        (polyDiff_C_coord_const z 29 X)) (polyDiffAt_coord 30 z)
    convert h0 using 1; ext j; dsimp only [dF]; fin_cases j <;> simp <;> ring
  let dG : Fin 43 → ℝ[X] := fun j =>
    let dG0 := dB j + (C (z 31) * dT j + C (z 32) * dH j)
    if 31 ≤ j.val ∧ j.val < 37 then dG0 +
      (match j.val - 31 with | 0 => cT z (by omega) | 1 => cH z (by omega) | 2 => X ^ 4 | 3 => X ^ 2 | 4 => X | _ => 1) else dG0
  have hdG : PolyDiffAt 43 (fun w => cB w (by omega) + C (w 31) * cT w (by omega) +
      C (w 32) * cH w (by omega) + C (w 33) * X ^ 4 + C (w 34) * X ^ 2 +
      C (w 35) * X + C (w 36)) z dG := by
    have h0 := polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add
      (polyDiffAt_add hdB (polyDiff_C_coord_mul z 31 hdT)) (polyDiff_C_coord_mul z 32 hdH))
      (polyDiff_C_coord_const z 33 (X ^ 4))) (polyDiff_C_coord_const z 34 (X ^ 2)))
      (polyDiff_C_coord_const z 35 X)) (polyDiffAt_coord 36 z)
    convert h0 using 1; ext j; dsimp only [dG]; fin_cases j <;> simp <;> ring
  let Fv := cA z (by omega) + C (z 24) * cB z (by omega) + C (z 25) * cT z (by omega) +
    C (z 26) * cH z (by omega) + C (z 27) * X ^ 4 + C (z 28) * X ^ 2 + C (z 29) * X + C (z 30)
  let Gv := cB z (by omega) + C (z 31) * cT z (by omega) + C (z 32) * cH z (by omega) +
    C (z 33) * X ^ 4 + C (z 34) * X ^ 2 + C (z 35) * X + C (z 36)
  let dY : Fin 43 → ℝ[X] := fun j =>
    let dY0 := (dF j * Gv + Fv * dG j) + (C (z 37) * dT j + C (z 38) * dH j)
    if 37 ≤ j.val ∧ j.val < 43 then dY0 +
      (match j.val - 37 with | 0 => cT z (by omega) | 1 => cH z (by omega) | 2 => X ^ 4 | 3 => X ^ 2 | 4 => X | _ => 1) else dY0
  have hdY : PolyDiffAt 43 (fun w => cubic7Poly w - X ^ 3) z dY := by
    have h0 := polyDiffAt_sub (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add
      (polyDiffAt_add (polyDiffAt_add (polyDiffAt_mul hdF hdG)
        (polyDiff_C_coord_mul z 37 hdT)) (polyDiff_C_coord_mul z 38 hdH))
        (polyDiff_C_coord_const z 39 (X ^ 4))) (polyDiff_C_coord_const z 40 (X ^ 2)))
        (polyDiff_C_coord_const z 41 X)) (polyDiffAt_coord 42 z)) (polyDiffAt_const (X ^ 3) z)
    unfold cubic7Poly; convert h0 using 1; ext j; dsimp only [dY, Fv, Gv]; fin_cases j <;> simp <;> ring
  have hderiv : (fderiv ℝ cubic7Map z (Pi.single k 1)) p = (dY k).coeff p.val :=
    by have h := fderiv_single_of_polyDiffAt hdY (fun i => i.val) (fun _ => 0) k p; simp only [sub_zero] at h; exact h
  rw [hderiv, pGet_getD]
  unfold evalC7JacCol
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range p.isLt]
  simp only [Option.map_some, Option.getD_some]
  set dp := dPolarBall zs st.pol k.val
  set dF0_b := pAdd (pAdd dp.2.2.2.1 (pScale (zs.getD 24 bZero) dp.2.2.2.2))
    (pAdd (pScale (zs.getD 25 bZero) dp.2.1) (pScale (zs.getD 26 bZero) dp.1))
  set dF1_b := if (k.val == 24) = true then pAdd dF0_b st.pol.B else dF0_b
  set dF_b := if (decide (25 ≤ k.val) && decide (k.val < 31)) = true then
    pAdd dF1_b ([st.pol.base.T, st.pol.base.H, pX4, pX2, pX1, pP1].getD (k.val - 25) []) else dF1_b
  set dG0_b := pAdd dp.2.2.2.2 (pAdd (pScale (zs.getD 31 bZero) dp.2.1) (pScale (zs.getD 32 bZero) dp.1))
  set dG_b := if (decide (31 ≤ k.val) && decide (k.val < 37)) = true then
    pAdd dG0_b ([st.pol.base.T, st.pol.base.H, pX4, pX2, pX1, pP1].getD (k.val - 31) []) else dG0_b
  set dY0_b := pAdd (pAdd (pMul dF_b st.G) (pMul st.F dG_b))
    (pAdd (pScale (zs.getD 37 bZero) dp.2.1) (pScale (zs.getD 38 bZero) dp.1))
  set dY_b := if (decide (37 ≤ k.val) && decide (k.val < 43)) = true then
    pAdd dY0_b ([st.pol.base.T, st.pol.base.H, pX4, pX2, pX1, pP1].getD (k.val - 37) []) else dY0_b
  have hdF1_m : PolyMem (if k.val = 24 then ((dA k + C (z 24) * dB k) + (C (z 25) * dT k + C (z 26) * dH k)) + cB z (by omega)
      else (dA k + C (z 24) * dB k) + (C (z 25) * dT k + C (z 26) * dH k)) dF1_b := by
    dsimp only [dF1_b, dF0_b]
    have h0 := polyMem_add (polyMem_add (hdA_m k) (polyMem_scale (hzs 24) (hdB_m k)))
      (polyMem_add (polyMem_scale (hzs 25) (hdT_m k)) (polyMem_scale (hzs 26) (hdH_m k)))
    by_cases hk : k.val = 24
    · simp only [hk, beq_iff_eq, ite_true]; exact polyMem_add h0 hst.pol.B
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => by simp only [beq_iff_eq] at h; exact absurd h hk)]; exact h0
  have hdF_m : PolyMem (dF k) dF_b := by
    dsimp only [dF, dF_b]
    by_cases hk : 25 ≤ k.val ∧ k.val < 31
    · simp only [hk, decide_true, Bool.and_self, ite_true]
      have hidx : ∀ j < 6, PolyMem (match j with | 0 => cT z (by omega) | 1 => cH z (by omega) | 2 => X ^ 4 | 3 => X ^ 2 | 4 => X | _ => (1 : ℝ[X])) ([st.pol.base.T, st.pol.base.H, pX4, pX2, pX1, pP1].getD j []) := by
        intro j hj; interval_cases j
        · exact hst.pol.base.T
        · exact hst.pol.base.H
        · exact pX4_mem
        · exact pX2_mem
        · exact pX1_mem
        · exact pP1_mem
      exact polyMem_add hdF1_m (hidx (k.val - 25) (by omega))
    · have hfalse : ¬((decide (25 ≤ k.val) && decide (k.val < 31)) = true) := by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hk
      rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => absurd h hfalse)]; exact hdF1_m
  have hdG_m : PolyMem (dG k) dG_b := by
    dsimp only [dG, dG_b, dG0_b]
    have h0 := polyMem_add (hdB_m k) (polyMem_add (polyMem_scale (hzs 31) (hdT_m k)) (polyMem_scale (hzs 32) (hdH_m k)))
    by_cases hk : 31 ≤ k.val ∧ k.val < 37
    · simp only [hk, decide_true, Bool.and_self, ite_true]
      have hidx : ∀ j < 6, PolyMem (match j with | 0 => cT z (by omega) | 1 => cH z (by omega) | 2 => X ^ 4 | 3 => X ^ 2 | 4 => X | _ => (1 : ℝ[X])) ([st.pol.base.T, st.pol.base.H, pX4, pX2, pX1, pP1].getD j []) := by
        intro j hj; interval_cases j
        · exact hst.pol.base.T
        · exact hst.pol.base.H
        · exact pX4_mem
        · exact pX2_mem
        · exact pX1_mem
        · exact pP1_mem
      exact polyMem_add h0 (hidx (k.val - 31) (by omega))
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hk)]; exact h0
  have hdY_m : PolyMem (dY k) dY_b := by
    dsimp only [dY, dY_b, dY0_b]
    have h0 := polyMem_add (polyMem_add (polyMem_mul hdF_m hst.G) (polyMem_mul hst.F hdG_m))
      (polyMem_add (polyMem_scale (hzs 37) (hdT_m k)) (polyMem_scale (hzs 38) (hdH_m k)))
    by_cases hk : 37 ≤ k.val ∧ k.val < 43
    · simp only [hk, decide_true, Bool.and_self, ite_true]
      have hidx : ∀ j < 6, PolyMem (match j with | 0 => cT z (by omega) | 1 => cH z (by omega) | 2 => X ^ 4 | 3 => X ^ 2 | 4 => X | _ => (1 : ℝ[X])) ([st.pol.base.T, st.pol.base.H, pX4, pX2, pX1, pP1].getD j []) := by
        intro j hj; interval_cases j
        · exact hst.pol.base.T
        · exact hst.pol.base.H
        · exact pX4_mem
        · exact pX2_mem
        · exact pX1_mem
        · exact pP1_mem
      exact polyMem_add h0 (hidx (k.val - 37) (by omega))
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hk)]; exact h0
  exact hdY_m p.val

set_option maxHeartbeats 800000 in
theorem evalC8JacCol_sound {z : VecN 55} {zs : List B224} {st : C8Ball}
    (hzs : ∀ i : Fin 55, (zs.getD i.val bZero).Mem (z i)) (hst : C8Mem z st)
    (k p : Fin 55) :
    (pGet (evalC8JacCol zs st k.val) p.val).Mem ((fderiv ℝ cubic8Map z (Pi.single k 1)) p) := by
  obtain ⟨dH, dT, _, dA, dB, hdH, hdT, _, hdA, hdB, hdH_m, hdT_m, _, hdA_m, hdB_m⟩ :=
    dPolar_sound (by omega) hzs hst.pol
  let oldR : Nat → ℝ[X] := fun
    | 0 => X | 1 => X ^ 2 | 2 => X ^ 4 | 3 => cH z (by omega) | 4 => cT z (by omega)
    | 5 => cB z (by omega) | _ => cA z (by omega)
  let dF0 : Fin 55 → ℝ[X] := fun j =>
    let dF0a := dA j + (C (z 27) * dH j + (C (z 28) * dT j + C (z 29) * dB j))
    if 24 ≤ j.val ∧ j.val < 30 then dF0a + oldR (j.val - 24) else dF0a
  have hdF0 : PolyDiffAt 55 (fun w => cA w (by omega) + C (w 24) * X + C (w 25) * X ^ 2 +
      C (w 26) * X ^ 4 + C (w 27) * cH w (by omega) + C (w 28) * cT w (by omega) +
      C (w 29) * cB w (by omega)) z dF0 := by
    have h0 := polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add
      (polyDiffAt_add hdA (polyDiff_C_coord_const z 24 X)) (polyDiff_C_coord_const z 25 (X ^ 2)))
      (polyDiff_C_coord_const z 26 (X ^ 4))) (polyDiff_C_coord_mul z 27 hdH))
      (polyDiff_C_coord_mul z 28 hdT)) (polyDiff_C_coord_mul z 29 hdB)
    convert h0 using 1; ext j; dsimp only [dF0, oldR]
    by_cases hj : 24 ≤ j.val ∧ j.val < 30
    · simp only [hj]; obtain ⟨hlo, hhi⟩ := hj; interval_cases hjv : j.val <;> simp [Fin.ext_iff, hjv] <;> ring
    · simp only [hj, ite_false]; have hne : ∀ m, 24 ≤ m → m < 30 → j.val ≠ m := fun m h1 h2 he => hj ⟨by omega, by omega⟩; simp [Fin.ext_iff, hne 24 (by omega) (by omega), hne 25 (by omega) (by omega), hne 26 (by omega) (by omega), hne 27 (by omega) (by omega), hne 28 (by omega) (by omega), hne 29 (by omega) (by omega)]; ring
  let dG0 : Fin 55 → ℝ[X] := fun j =>
    let dG0a := dB j + (C (z 33) * dH j + C (z 34) * dT j)
    if 30 ≤ j.val ∧ j.val < 35 then dG0a + oldR (j.val - 30) else dG0a
  have hdG0 : PolyDiffAt 55 (fun w => cB w (by omega) + C (w 30) * X + C (w 31) * X ^ 2 +
      C (w 32) * X ^ 4 + C (w 33) * cH w (by omega) + C (w 34) * cT w (by omega)) z dG0 := by
    have h0 := polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add hdB
      (polyDiff_C_coord_const z 30 X)) (polyDiff_C_coord_const z 31 (X ^ 2)))
      (polyDiff_C_coord_const z 32 (X ^ 4))) (polyDiff_C_coord_mul z 33 hdH))
      (polyDiff_C_coord_mul z 34 hdT)
    convert h0 using 1; ext j; dsimp only [dG0, oldR]
    by_cases hj : 30 ≤ j.val ∧ j.val < 35
    · simp only [hj]; obtain ⟨hlo, hhi⟩ := hj; interval_cases hjv : j.val <;> simp [Fin.ext_iff, hjv] <;> ring
    · simp only [hj, ite_false]; have hne : ∀ m, 30 ≤ m → m < 35 → j.val ≠ m := fun m h1 h2 he => hj ⟨by omega, by omega⟩; simp [Fin.ext_iff, hne 30 (by omega) (by omega), hne 31 (by omega) (by omega), hne 32 (by omega) (by omega), hne 33 (by omega) (by omega), hne 34 (by omega) (by omega)]; ring
  let F0v := cA z (by omega) + C (z 24) * X + C (z 25) * X ^ 2 + C (z 26) * X ^ 4 +
    C (z 27) * cH z (by omega) + C (z 28) * cT z (by omega) + C (z 29) * cB z (by omega)
  let G0v := cB z (by omega) + C (z 30) * X + C (z 31) * X ^ 2 + C (z 32) * X ^ 4 +
    C (z 33) * cH z (by omega) + C (z 34) * cT z (by omega)
  let Zv := F0v * G0v
  let dZ : Fin 55 → ℝ[X] := fun j => dF0 j * G0v + F0v * dG0 j
  have hdZ := polyDiffAt_mul hdF0 hdG0
  let dP0 : Fin 55 → ℝ[X] := fun j =>
    let dP0a := dZ j + (C (z 38) * dH j + (C (z 39) * dT j + (C (z 40) * dB j + C (z 41) * dA j)))
    if 35 ≤ j.val ∧ j.val < 42 then dP0a + oldR (j.val - 35) else dP0a
  have hdP0 : PolyDiffAt 55 (fun w =>
      (cA w (by omega) + C (w 24) * X + C (w 25) * X ^ 2 + C (w 26) * X ^ 4 +
        C (w 27) * cH w (by omega) + C (w 28) * cT w (by omega) + C (w 29) * cB w (by omega)) *
      (cB w (by omega) + C (w 30) * X + C (w 31) * X ^ 2 + C (w 32) * X ^ 4 +
        C (w 33) * cH w (by omega) + C (w 34) * cT w (by omega)) +
      C (w 35) * X + C (w 36) * X ^ 2 + C (w 37) * X ^ 4 + C (w 38) * cH w (by omega) +
      C (w 39) * cT w (by omega) + C (w 40) * cB w (by omega) + C (w 41) * cA w (by omega)) z dP0 := by
    have h0 := polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add
      (polyDiffAt_add (polyDiffAt_add hdZ (polyDiff_C_coord_const z 35 X))
        (polyDiff_C_coord_const z 36 (X ^ 2))) (polyDiff_C_coord_const z 37 (X ^ 4)))
        (polyDiff_C_coord_mul z 38 hdH)) (polyDiff_C_coord_mul z 39 hdT))
        (polyDiff_C_coord_mul z 40 hdB)) (polyDiff_C_coord_mul z 41 hdA)
    convert h0 using 1; ext j; dsimp only [dP0, dZ, F0v, G0v, oldR]
    by_cases hj : 35 ≤ j.val ∧ j.val < 42
    · simp only [hj]; obtain ⟨hlo, hhi⟩ := hj; interval_cases hjv : j.val <;> simp [Fin.ext_iff, hjv] <;> ring
    · simp only [hj, ite_false]; have hne : ∀ m, 35 ≤ m → m < 42 → j.val ≠ m := fun m h1 h2 he => hj ⟨by omega, by omega⟩; simp [Fin.ext_iff, hne 35 (by omega) (by omega), hne 36 (by omega) (by omega), hne 37 (by omega) (by omega), hne 38 (by omega) (by omega), hne 39 (by omega) (by omega), hne 40 (by omega) (by omega), hne 41 (by omega) (by omega)]; ring
  let dQ0 : Fin 55 → ℝ[X] := fun j =>
    let dQ0a := dT j + C (z 45) * dH j
    if 42 ≤ j.val ∧ j.val < 46 then dQ0a + oldR (j.val - 42) else dQ0a
  have hdQ0 : PolyDiffAt 55 (fun w => cT w (by omega) + C (w 42) * X + C (w 43) * X ^ 2 +
      C (w 44) * X ^ 4 + C (w 45) * cH w (by omega)) z dQ0 := by
    have h0 := polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add hdT
      (polyDiff_C_coord_const z 42 X)) (polyDiff_C_coord_const z 43 (X ^ 2)))
      (polyDiff_C_coord_const z 44 (X ^ 4))) (polyDiff_C_coord_mul z 45 hdH)
    convert h0 using 1; ext j; dsimp only [dQ0, oldR]
    by_cases hj : 42 ≤ j.val ∧ j.val < 46
    · simp only [hj]; obtain ⟨hlo, hhi⟩ := hj; interval_cases hjv : j.val <;> simp [Fin.ext_iff, hjv] <;> ring
    · simp only [hj, ite_false]; have hne : ∀ m, 42 ≤ m → m < 46 → j.val ≠ m := fun m h1 h2 he => hj ⟨by omega, by omega⟩; simp [Fin.ext_iff, hne 42 (by omega) (by omega), hne 43 (by omega) (by omega), hne 44 (by omega) (by omega), hne 45 (by omega) (by omega)]
  let P0v := Zv + C (z 35) * X + C (z 36) * X ^ 2 + C (z 37) * X ^ 4 +
    C (z 38) * cH z (by omega) + C (z 39) * cT z (by omega) + C (z 40) * cB z (by omega) + C (z 41) * cA z (by omega)
  let Q0v := cT z (by omega) + C (z 42) * X + C (z 43) * X ^ 2 + C (z 44) * X ^ 4 + C (z 45) * cH z (by omega)
  let extR : Nat → ℝ[X] := fun | 7 => Zv | 8 => 1 | j => oldR j
  let dY : Fin 55 → ℝ[X] := fun j =>
    let dY0 := (dP0 j * Q0v + P0v * dQ0 j) +
      (C (z 49) * dH j + (C (z 50) * dT j + (C (z 51) * dB j + (C (z 52) * dA j + C (z 53) * dZ j))))
    if 46 ≤ j.val ∧ j.val < 55 then dY0 + extR (j.val - 46) else dY0
  have hdY : PolyDiffAt 55 (fun w => cubic8Poly w - X ^ 3) z dY := by
    have h0 := polyDiffAt_sub (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add
      (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add
        (polyDiffAt_mul hdP0 hdQ0) (polyDiff_C_coord_const z 46 X))
        (polyDiff_C_coord_const z 47 (X ^ 2))) (polyDiff_C_coord_const z 48 (X ^ 4)))
        (polyDiff_C_coord_mul z 49 hdH)) (polyDiff_C_coord_mul z 50 hdT))
        (polyDiff_C_coord_mul z 51 hdB)) (polyDiff_C_coord_mul z 52 hdA))
        (polyDiff_C_coord_mul z 53 hdZ)) (polyDiffAt_coord 54 z)) (polyDiffAt_const (X ^ 3) z)
    unfold cubic8Poly; convert h0 using 1; ext j; dsimp only [dY, extR, oldR, P0v, Q0v, Zv, dZ, F0v, G0v]
    by_cases hj : 46 ≤ j.val ∧ j.val < 55
    · simp only [hj]; obtain ⟨hlo, hhi⟩ := hj; interval_cases hjv : j.val <;> simp [Fin.ext_iff, hjv] <;> ring
    · simp only [hj, ite_false]; have hne : ∀ m, 46 ≤ m → m < 55 → j.val ≠ m := fun m h1 h2 he => hj ⟨by omega, by omega⟩; simp [Fin.ext_iff, hne 46 (by omega) (by omega), hne 47 (by omega) (by omega), hne 48 (by omega) (by omega), hne 49 (by omega) (by omega), hne 50 (by omega) (by omega), hne 51 (by omega) (by omega), hne 52 (by omega) (by omega), hne 53 (by omega) (by omega), hne 54 (by omega) (by omega)]; ring
  have hderiv : (fderiv ℝ cubic8Map z (Pi.single k 1)) p = (dY k).coeff p.val :=
    by have h := fderiv_single_of_polyDiffAt hdY (fun i => i.val) (fun _ => 0) k p; simp only [sub_zero] at h; exact h
  rw [hderiv, pGet_getD]
  unfold evalC8JacCol
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range p.isLt]
  simp only [Option.map_some, Option.getD_some]
  have hold_m : ∀ j < 7, PolyMem (oldR j) ([pX1, pX2, pX4, st.pol.base.H, st.pol.base.T, st.pol.B, st.pol.A].getD j []) := by
    intro j hj; interval_cases j <;> dsimp [oldR]
    · exact pX1_mem
    · exact pX2_mem
    · exact pX4_mem
    · exact hst.pol.base.H
    · exact hst.pol.base.T
    · exact hst.pol.B
    · exact hst.pol.A
  set dp := dPolarBall zs st.pol k.val
  set old_b := [pX1, pX2, pX4, st.pol.base.H, st.pol.base.T, st.pol.B, st.pol.A]
  set dF0a_b := pAdd dp.2.2.2.1 (pAdd (pScale (zs.getD 27 bZero) dp.1) (pAdd (pScale (zs.getD 28 bZero) dp.2.1) (pScale (zs.getD 29 bZero) dp.2.2.2.2)))
  set dF0_b := if (decide (24 ≤ k.val) && decide (k.val < 30)) = true then pAdd dF0a_b (old_b.getD (k.val - 24) []) else dF0a_b
  set dG0a_b := pAdd dp.2.2.2.2 (pAdd (pScale (zs.getD 33 bZero) dp.1) (pScale (zs.getD 34 bZero) dp.2.1))
  set dG0_b := if (decide (30 ≤ k.val) && decide (k.val < 35)) = true then pAdd dG0a_b (old_b.getD (k.val - 30) []) else dG0a_b
  set dZ_b := pAdd (pMul dF0_b st.G0) (pMul st.F0 dG0_b)
  set dP0a_b := pAdd dZ_b (pAdd (pScale (zs.getD 38 bZero) dp.1) (pAdd (pScale (zs.getD 39 bZero) dp.2.1) (pAdd (pScale (zs.getD 40 bZero) dp.2.2.2.2) (pScale (zs.getD 41 bZero) dp.2.2.2.1))))
  set dP0_b := if (decide (35 ≤ k.val) && decide (k.val < 42)) = true then pAdd dP0a_b (old_b.getD (k.val - 35) []) else dP0a_b
  set dQ0a_b := pAdd dp.2.1 (pScale (zs.getD 45 bZero) dp.1)
  set dQ0_b := if (decide (42 ≤ k.val) && decide (k.val < 46)) = true then pAdd dQ0a_b (old_b.getD (k.val - 42) []) else dQ0a_b
  set dY0_b := pAdd (pAdd (pMul dP0_b st.Q0) (pMul st.P0 dQ0_b))
    (pAdd (pScale (zs.getD 49 bZero) dp.1) (pAdd (pScale (zs.getD 50 bZero) dp.2.1)
      (pAdd (pScale (zs.getD 51 bZero) dp.2.2.2.2) (pAdd (pScale (zs.getD 52 bZero) dp.2.2.2.1) (pScale (zs.getD 53 bZero) dZ_b)))))
  set dY_b := if (decide (46 ≤ k.val) && decide (k.val < 55)) = true then pAdd dY0_b ((old_b ++ [st.Z, pP1]).getD (k.val - 46) []) else dY0_b
  have hdF0_m : PolyMem (dF0 k) dF0_b := by
    dsimp only [dF0, dF0_b, dF0a_b, old_b]
    have h0 := polyMem_add (hdA_m k) (polyMem_add (polyMem_scale (hzs 27) (hdH_m k))
      (polyMem_add (polyMem_scale (hzs 28) (hdT_m k)) (polyMem_scale (hzs 29) (hdB_m k))))
    by_cases hk : 24 ≤ k.val ∧ k.val < 30
    · simp only [hk, decide_true, Bool.and_self, ite_true]; exact polyMem_add h0 (hold_m (k.val - 24) (by omega))
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hk)]; exact h0
  have hdG0_m : PolyMem (dG0 k) dG0_b := by
    dsimp only [dG0, dG0_b, dG0a_b, old_b]
    have h0 := polyMem_add (hdB_m k) (polyMem_add (polyMem_scale (hzs 33) (hdH_m k)) (polyMem_scale (hzs 34) (hdT_m k)))
    by_cases hk : 30 ≤ k.val ∧ k.val < 35
    · simp only [hk, decide_true, Bool.and_self, ite_true]; exact polyMem_add h0 (hold_m (k.val - 30) (by omega))
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hk)]; exact h0
  have hdZ_m : PolyMem (dZ k) dZ_b := polyMem_add (polyMem_mul hdF0_m hst.G0) (polyMem_mul hst.F0 hdG0_m)
  have hdP0_m : PolyMem (dP0 k) dP0_b := by
    dsimp only [dP0, dP0_b, dP0a_b, old_b]
    have h0 := polyMem_add hdZ_m (polyMem_add (polyMem_scale (hzs 38) (hdH_m k))
      (polyMem_add (polyMem_scale (hzs 39) (hdT_m k)) (polyMem_add (polyMem_scale (hzs 40) (hdB_m k)) (polyMem_scale (hzs 41) (hdA_m k)))))
    by_cases hk : 35 ≤ k.val ∧ k.val < 42
    · simp only [hk, decide_true, Bool.and_self, ite_true]; exact polyMem_add h0 (hold_m (k.val - 35) (by omega))
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hk)]; exact h0
  have hdQ0_m : PolyMem (dQ0 k) dQ0_b := by
    dsimp only [dQ0, dQ0_b, dQ0a_b, old_b]
    have h0 := polyMem_add (hdT_m k) (polyMem_scale (hzs 45) (hdH_m k))
    by_cases hk : 42 ≤ k.val ∧ k.val < 46
    · simp only [hk, decide_true, Bool.and_self, ite_true]; exact polyMem_add h0 (hold_m (k.val - 42) (by omega))
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hk)]; exact h0
  have hdY_m : PolyMem (dY k) dY_b := by
    dsimp only [dY, dY_b, dY0_b, old_b]
    have h0 := polyMem_add (polyMem_add (polyMem_mul hdP0_m hst.Q0) (polyMem_mul hst.P0 hdQ0_m))
      (polyMem_add (polyMem_scale (hzs 49) (hdH_m k)) (polyMem_add (polyMem_scale (hzs 50) (hdT_m k))
        (polyMem_add (polyMem_scale (hzs 51) (hdB_m k)) (polyMem_add (polyMem_scale (hzs 52) (hdA_m k)) (polyMem_scale (hzs 53) hdZ_m)))))
    by_cases hk : 46 ≤ k.val ∧ k.val < 55
    · simp only [hk, decide_true, Bool.and_self, ite_true]
      have hext : ∀ j < 9, PolyMem (extR j) (([pX1, pX2, pX4, st.pol.base.H, st.pol.base.T, st.pol.B, st.pol.A] ++ [st.Z, pP1]).getD j []) := by
        intro j hj; interval_cases j <;> dsimp [extR, oldR]
        · exact pX1_mem
        · exact pX2_mem
        · exact pX4_mem
        · exact hst.pol.base.H
        · exact hst.pol.base.T
        · exact hst.pol.B
        · exact hst.pol.A
        · exact hst.Z
        · exact pP1_mem
      exact polyMem_add h0 (hext (k.val - 46) (by omega))
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hk)]; exact h0
  exact hdY_m p.val

end Ch6Upper.CubicLine
