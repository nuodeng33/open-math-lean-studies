module

public import StructureCompetition.Symmetric.Spectral
public import StructureCompetition.NormRobustness
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Schatten `t`-Norm and Operator-Norm Exact Menu Errors (§2 of `SYMMETRIC.md`)

Formalizes:
- `schattenNorm t ht : RealNorm (HermMat 𝕜 n)` for `1 ≤ t < ∞` (triangle inequality via
  convexity of `|·|^t`, Parseval's identity, and `ℓ^t` Minkowski).
- `opNormHerm : RealNorm (HermMat 𝕜 n)` (operator / spectral norm).
- Exact Schatten `t`-norm distance from `Y` to `sigLocus 𝕜 n m p` (`B_p`).
- Exact formulas for the signature family when `1 ≤ m ≤ n` (effective strategies for `2 ≤ m ≤ n`):
  `(W_inf)^t = 1 - m / n`, `(W_1)^t = 1 - ⌊m / 2⌋ / n`.
- Strict gap `W_inf = 0 < W_1` at `m = n` under EVERY `RealNorm` (via `NormRobustness.lean`).
- Operator-norm exact results: for `m < n`, `W_inf = W_1 = 1`; for `m = n`, `W_inf = 0` and
  every menu omitting a signature has `menuErr = 1`.
- Single-strategy families at the boundary budgets `m = 1` (`W_inf^t = W_1^t = 1 - 1/n`) and `m > n` (`W_inf = W_1 = 0`).
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Matrix

namespace StructureCompetition

open HermMat

variable {𝕜 : Type*} [RCLike 𝕜]

section EigenvalueScaling

variable {n : ℕ}

private lemma finrank_span_onb (b : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (S : Finset (Fin n)) :
    Module.finrank 𝕜 (Submodule.span 𝕜 ((fun j => b j) '' (S : Set (Fin n)))) = S.card := by
  have hli : LinearIndependent 𝕜 (fun j : (S : Set (Fin n)) => b j.1) :=
    b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [Set.image_eq_range, finrank_span_eq_card hli]; simp

private lemma inner_eq_zero_of_mem_span_onb
    {b : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))} {S : Finset (Fin n)}
    {x : EuclideanSpace 𝕜 (Fin n)}
    (hx : x ∈ Submodule.span 𝕜 ((fun j => b j) '' (S : Set (Fin n))))
    {j : Fin n} (hj : j ∉ S) :
    inner 𝕜 (b j) x = 0 := by
  refine Submodule.span_induction (p := fun y _ => inner 𝕜 (b j) y = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, rfl⟩
    exact b.orthonormal.2 (fun h => hj (h ▸ hi))
  · simp
  · intro a c _ _ ha hc; rw [inner_add_right, ha, hc, add_zero]
  · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]

lemma eigDesc_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (Y : HermMat 𝕜 n) (k : Fin n) :
    eigDesc (c • Y) k = c * eigDesc Y k := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp only [zero_smul, zero_mul]
    have h0 : ∀ j : Fin n, eigDesc (0 : HermMat 𝕜 n) j = 0 := fun j => by
      have h := mulVec_eigBasis (0 : HermMat 𝕜 n) j
      simp only [coe_zero, Matrix.zero_mulVec] at h
      have hv : (eigBasis (0 : HermMat 𝕜 n) j).ofLp ≠ 0 := fun h0 =>
        (eigBasis (0 : HermMat 𝕜 n)).orthonormal.ne_zero j (WithLp.ofLp_injective 2 h0)
      have hc0 : (eigDesc (0 : HermMat 𝕜 n) j : 𝕜) = 0 :=
        (smul_eq_zero.mp h.symm).resolve_right hv
      exact_mod_cast hc0
    exact h0 k
  · have hle : eigDesc (c • Y) k ≤ c * eigDesc Y k := by
      let V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
        Submodule.span 𝕜 ((fun j => eigBasis Y j) '' (Finset.Ici k : Set (Fin n)))
      have hV : Module.finrank 𝕜 V = n - k.1 := by rw [finrank_span_onb, Fin.card_Ici]
      obtain ⟨x, hxV, hx1, hge⟩ := exists_unit_rayleigh_ge (c • Y) k V hV.ge
      rw [rayleigh_smul] at hge
      have hYle : rayleigh Y x ≤ eigDesc Y k := by
        rw [rayleigh_spectral]
        calc ∑ j : Fin n, eigDesc Y j * ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2
            ≤ ∑ j : Fin n, eigDesc Y k * ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hjk : k ≤ j
              · exact mul_le_mul_of_nonneg_right (eigDesc_antitone Y hjk) (sq_nonneg _)
              · simp [inner_eq_zero_of_mem_span_onb hxV (by simp [hjk] : j ∉ Finset.Ici k)]
          _ = eigDesc Y k := by rw [← Finset.mul_sum, sum_norm_sq_eigBasis, hx1, one_pow, mul_one]
      exact hge.trans (mul_le_mul_of_nonneg_left hYle hpos.le)
    have hge : c * eigDesc Y k ≤ eigDesc (c • Y) k := by
      let V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
        Submodule.span 𝕜 ((fun j => eigBasis Y j) '' (Finset.Iic k : Set (Fin n)))
      have hV : Module.finrank 𝕜 V = k.1 + 1 := by rw [finrank_span_onb, Fin.card_Iic]
      obtain ⟨x, hxV, hx1, hle'⟩ := exists_unit_rayleigh_le (c • Y) k V hV.ge
      rw [rayleigh_smul] at hle'
      have hYge : eigDesc Y k ≤ rayleigh Y x := by
        rw [rayleigh_spectral]
        calc eigDesc Y k
            = eigDesc Y k * ∑ j : Fin n, ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2 := by
              rw [sum_norm_sq_eigBasis, hx1, one_pow, mul_one]
          _ = ∑ j : Fin n, eigDesc Y k * ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2 := by rw [Finset.mul_sum]
          _ ≤ ∑ j : Fin n, eigDesc Y j * ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hjk : j ≤ k
              · exact mul_le_mul_of_nonneg_right (eigDesc_antitone Y hjk) (sq_nonneg _)
              · simp [inner_eq_zero_of_mem_span_onb hxV (by simp [hjk] : j ∉ Finset.Iic k)]
      exact (mul_le_mul_of_nonneg_left hYge hpos.le).trans hle'
    linarith

lemma eigDesc_zero (k : Fin n) : eigDesc (0 : HermMat 𝕜 n) k = 0 := by
  have h := eigDesc_smul_nonneg (le_refl (0 : ℝ)) (0 : HermMat 𝕜 n) k
  simpa using h

lemma eigDesc_diag_of_antitone {d : Fin n → ℝ} (hd : Antitone d) (k : Fin n) :
    eigDesc (HermMat.diag (𝕜 := 𝕜) d) k = d k := by
  let e : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) 𝕜
  have hinner_e : ∀ (j : Fin n) (x : EuclideanSpace 𝕜 (Fin n)), inner 𝕜 (e j) x = x.ofLp j := by
    intro j x
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [e, EuclideanSpace.basisFun_apply, dotProduct, Pi.star_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hray : ∀ x : EuclideanSpace 𝕜 (Fin n),
      rayleigh (HermMat.diag (𝕜 := 𝕜) d) x = ∑ i : Fin n, d i * ‖x.ofLp i‖ ^ 2 := by
    intro x
    rw [rayleigh_eq_re_dotProduct]
    simp only [diag_coe, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : star (x.ofLp i) * ((d i : 𝕜) * x.ofLp i) = ((d i * ‖x.ofLp i‖ ^ 2 : ℝ) : 𝕜) := by
      calc star (x.ofLp i) * ((d i : 𝕜) * x.ofLp i)
          = (d i : 𝕜) * (x.ofLp i * star (x.ofLp i)) := by ring
        _ = (d i : 𝕜) * ((‖x.ofLp i‖ ^ 2 : ℝ) : 𝕜) := by rw [mul_star_self]
        _ = ((d i * ‖x.ofLp i‖ ^ 2 : ℝ) : 𝕜) := by rw [RCLike.ofReal_mul]
    rw [this, RCLike.ofReal_re]
  have hle : eigDesc (HermMat.diag (𝕜 := 𝕜) d) k ≤ d k := by
    let V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
      Submodule.span 𝕜 ((fun j => e j) '' (Finset.Ici k : Set (Fin n)))
    have hV : Module.finrank 𝕜 V = n - k.1 := by rw [finrank_span_onb, Fin.card_Ici]
    obtain ⟨x, hxV, hx1, hge⟩ := exists_unit_rayleigh_ge (HermMat.diag (𝕜 := 𝕜) d) k V hV.ge
    rw [hray] at hge
    have hsum : ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq x
      rw [hx1, one_pow] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    calc eigDesc (HermMat.diag (𝕜 := 𝕜) d) k
        ≤ ∑ i : Fin n, d i * ‖x.ofLp i‖ ^ 2 := hge
      _ ≤ ∑ i : Fin n, d k * ‖x.ofLp i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hik : k ≤ i
          · exact mul_le_mul_of_nonneg_right (hd hik) (sq_nonneg _)
          · have h0 := inner_eq_zero_of_mem_span_onb hxV (by simp [hik] : i ∉ Finset.Ici k)
            rw [hinner_e] at h0; simp [h0]
      _ = d k := by rw [← Finset.mul_sum, hsum, mul_one]
  have hge : d k ≤ eigDesc (HermMat.diag (𝕜 := 𝕜) d) k := by
    let V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
      Submodule.span 𝕜 ((fun j => e j) '' (Finset.Iic k : Set (Fin n)))
    have hV : Module.finrank 𝕜 V = k.1 + 1 := by rw [finrank_span_onb, Fin.card_Iic]
    obtain ⟨x, hxV, hx1, hle'⟩ := exists_unit_rayleigh_le (HermMat.diag (𝕜 := 𝕜) d) k V hV.ge
    rw [hray] at hle'
    have hsum : ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq x
      rw [hx1, one_pow] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    calc d k
        = d k * ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 := by rw [hsum, mul_one]
      _ = ∑ i : Fin n, d k * ‖x.ofLp i‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin n, d i * ‖x.ofLp i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hik : i ≤ k
          · exact mul_le_mul_of_nonneg_right (hd hik) (sq_nonneg _)
          · have h0 := inner_eq_zero_of_mem_span_onb hxV (by simp [hik] : i ∉ Finset.Iic k)
            rw [hinner_e] at h0; simp [h0]
      _ ≤ eigDesc (HermMat.diag (𝕜 := 𝕜) d) k := hle'
  linarith

end EigenvalueScaling

/-! ### Schatten `t`-norm as a `RealNorm (HermMat 𝕜 n)` -/

section SchattenNormDef

variable {n : ℕ}

/-- Key convexity + Parseval inequality: for any orthonormal basis `u` and `1 ≤ t`,
`∑_i |⟨u_i, A u_i⟩|^t ≤ ∑_j |λ_j(A)|^t`. -/
lemma sum_rpow_rayleigh_le_sum_rpow_eigDesc (A : HermMat 𝕜 n)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    {t : ℝ} (ht : 1 ≤ t) :
    ∑ i : Fin n, |rayleigh A (u i)| ^ t ≤ ∑ j : Fin n, |eigDesc A j| ^ t := by
  have ht0 : 0 ≤ t := by linarith
  have hrow : ∀ i : Fin n,
      |rayleigh A (u i)| ^ t ≤
        ∑ j : Fin n, ‖inner 𝕜 (eigBasis A j) (u i)‖ ^ 2 * |eigDesc A j| ^ t := by
    intro i
    rw [rayleigh_spectral]
    have habs : |∑ j : Fin n, eigDesc A j * ‖inner 𝕜 (eigBasis A j) (u i)‖ ^ 2| ≤
        ∑ j : Fin n, ‖inner 𝕜 (eigBasis A j) (u i)‖ ^ 2 * |eigDesc A j| := by
      calc |∑ j : Fin n, eigDesc A j * ‖inner 𝕜 (eigBasis A j) (u i)‖ ^ 2|
          ≤ ∑ j : Fin n, |eigDesc A j * ‖inner 𝕜 (eigBasis A j) (u i)‖ ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, ‖inner 𝕜 (eigBasis A j) (u i)‖ ^ 2 * |eigDesc A j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖inner 𝕜 (eigBasis A j) (u i)‖), mul_comm]
    have hw_sum : ∑ j : Fin n, ‖inner 𝕜 (eigBasis A j) (u i)‖ ^ 2 = 1 := by
      rw [sum_norm_sq_eigBasis, u.orthonormal.1 i, one_pow]
    have hconv := (convexOn_rpow ht).map_sum_le (t := Finset.univ)
      (w := fun j => ‖inner 𝕜 (eigBasis A j) (u i)‖ ^ 2)
      (p := fun j => |eigDesc A j|)
      (fun j _ => sq_nonneg _) hw_sum (fun j _ => abs_nonneg _)
    calc |∑ j : Fin n, eigDesc A j * ‖inner 𝕜 (eigBasis A j) (u i)‖ ^ 2| ^ t
        ≤ (∑ j : Fin n, ‖inner 𝕜 (eigBasis A j) (u i)‖ ^ 2 * |eigDesc A j|) ^ t :=
          Real.rpow_le_rpow (abs_nonneg _) habs ht0
      _ ≤ ∑ j : Fin n, ‖inner 𝕜 (eigBasis A j) (u i)‖ ^ 2 * |eigDesc A j| ^ t := by
          simpa [smul_eq_mul] using hconv
  calc ∑ i : Fin n, |rayleigh A (u i)| ^ t
      ≤ ∑ i : Fin n, ∑ j : Fin n, ‖inner 𝕜 (eigBasis A j) (u i)‖ ^ 2 * |eigDesc A j| ^ t :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = ∑ j : Fin n, (∑ i : Fin n, ‖inner 𝕜 (eigBasis A j) (u i)‖ ^ 2) * |eigDesc A j| ^ t := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ = ∑ j : Fin n, |eigDesc A j| ^ t := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcol : ∑ i : Fin n, ‖inner 𝕜 (eigBasis A j) (u i)‖ ^ 2 = 1 := by
          have h1 : ∀ i, ‖inner 𝕜 (eigBasis A j) (u i)‖ = ‖inner 𝕜 (u i) (eigBasis A j)‖ :=
            fun i => by rw [← inner_conj_symm, RCLike.norm_conj]
          simp_rw [h1]
          have h2 := u.sum_sq_norm_inner_right (eigBasis A j)
          rw [(eigBasis A).orthonormal.1 j, one_pow] at h2
          exact h2
        rw [hcol, one_mul]

/-- The Schatten `t`-norm `(∑_k |λ_k(Y)|^t)^(1/t)` for `1 ≤ t < ∞`, as a `RealNorm (HermMat 𝕜 n)`. -/
noncomputable def schattenNorm (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    RealNorm (HermMat 𝕜 n) where
  toFun Y := (∑ k : Fin n, |eigDesc Y k| ^ t) ^ (1 / t)
  map_add_le' X Y := by
    have ht0 : 0 ≤ t := by linarith
    let u := eigBasis (X + Y)
    have hdiag : ∀ k : Fin n, eigDesc (X + Y) k = rayleigh X (u k) + rayleigh Y (u k) := by
      intro k
      have h1 : eigDesc (X + Y) k = rayleigh (X + Y) (u k) := by
        rw [rayleigh_spectral, Finset.sum_eq_single k]
        · simp [u, (eigBasis (X + Y)).orthonormal.1 k]
        · intro j _ hne; simp [u, (eigBasis (X + Y)).orthonormal.2 hne]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [h1, rayleigh_add]
    have hmink : (∑ k : Fin n, |rayleigh X (u k) + rayleigh Y (u k)| ^ t) ^ (1 / t) ≤
        (∑ k : Fin n, |rayleigh X (u k)| ^ t) ^ (1 / t) +
        (∑ k : Fin n, |rayleigh Y (u k)| ^ t) ^ (1 / t) := by
      have h1 : (∑ k : Fin n, |rayleigh X (u k) + rayleigh Y (u k)| ^ t) ^ (1 / t) ≤
          (∑ k : Fin n, (|rayleigh X (u k)| + |rayleigh Y (u k)|) ^ t) ^ (1 / t) := by
        gcongr with k _
        exact abs_add_le _ _
      have h2 := Real.Lp_add_le (s := (Finset.univ : Finset (Fin n)))
        (f := fun k => |rayleigh X (u k)|) (g := fun k => |rayleigh Y (u k)|) ht
      have h2' : (∑ k : Fin n, (|rayleigh X (u k)| + |rayleigh Y (u k)|) ^ t) ^ (1 / t) ≤
          (∑ k : Fin n, |rayleigh X (u k)| ^ t) ^ (1 / t) +
          (∑ k : Fin n, |rayleigh Y (u k)| ^ t) ^ (1 / t) := by
        have hpos_add : ∀ k : Fin n,
            abs (|rayleigh X (u k)| + |rayleigh Y (u k)|) = |rayleigh X (u k)| + |rayleigh Y (u k)| :=
          fun k => abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        simpa [Real.norm_eq_abs, abs_abs, hpos_add] using h2
      exact h1.trans h2'
    calc (∑ k : Fin n, |eigDesc (X + Y) k| ^ t) ^ (1 / t)
        = (∑ k : Fin n, |rayleigh X (u k) + rayleigh Y (u k)| ^ t) ^ (1 / t) := by
          simp_rw [hdiag]
      _ ≤ (∑ k : Fin n, |rayleigh X (u k)| ^ t) ^ (1 / t) +
          (∑ k : Fin n, |rayleigh Y (u k)| ^ t) ^ (1 / t) := hmink
      _ ≤ (∑ j : Fin n, |eigDesc X j| ^ t) ^ (1 / t) +
          (∑ j : Fin n, |eigDesc Y j| ^ t) ^ (1 / t) := by
          exact add_le_add
            (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
              (sum_rpow_rayleigh_le_sum_rpow_eigDesc X u ht) (by positivity))
            (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
              (sum_rpow_rayleigh_le_sum_rpow_eigDesc Y u ht) (by positivity))
  map_smul' c Y := by
    have htpos : 0 < t := by linarith
    have hsum_eq : ∑ k : Fin n, |eigDesc (c • Y) k| ^ t =
        |c| ^ t * ∑ k : Fin n, |eigDesc Y k| ^ t := by
      rcases le_or_gt 0 c with hc | hc
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [eigDesc_smul_nonneg hc, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      · have hneg : c • Y = (-c) • (-Y) := by rw [smul_neg, neg_smul, neg_neg]
        rw [hneg, Finset.mul_sum]
        have hsum_neg : ∑ k : Fin n, |eigDesc (-Y) k| ^ t = ∑ k : Fin n, |eigDesc Y k| ^ t := by
          refine Finset.sum_bij (fun k _ => (⟨n - 1 - k.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
          · intro b _; exact ⟨⟨n - 1 - b.1, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
          · intro k _; rw [eigDesc_neg, abs_neg]
        calc ∑ k : Fin n, |eigDesc ((-c) • (-Y)) k| ^ t
            = ∑ k : Fin n, |c| ^ t * |eigDesc (-Y) k| ^ t := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [eigDesc_smul_nonneg (by linarith), abs_mul, abs_neg,
                Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
          _ = |c| ^ t * ∑ k : Fin n, |eigDesc (-Y) k| ^ t := by rw [← Finset.mul_sum]
          _ = |c| ^ t * ∑ k : Fin n, |eigDesc Y k| ^ t := by rw [hsum_neg]
          _ = ∑ k : Fin n, |c| ^ t * |eigDesc Y k| ^ t := by rw [Finset.mul_sum]
    rw [hsum_eq, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel htpos.ne', Real.rpow_one]
  eq_zero_of_map_eq_zero' Y hY := by
    have htpos : 0 < t := by linarith
    have hsum0 : ∑ k : Fin n, |eigDesc Y k| ^ t = 0 := by
      have hnn : 0 ≤ ∑ k : Fin n, |eigDesc Y k| ^ t :=
        Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _
      have := congrArg (fun r : ℝ => r ^ t) hY
      rw [← Real.rpow_mul hnn, one_div_mul_cancel htpos.ne', Real.rpow_one,
        Real.zero_rpow htpos.ne'] at this
      exact this
    have hall : ∀ k : Fin n, eigDesc Y k = 0 := fun k => by
      have hk : |eigDesc Y k| ^ t = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)).mp
          hsum0 k (Finset.mem_univ k)
      have habs : |eigDesc Y k| = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) t).ne' hk
      exact abs_eq_zero.mp habs
    rw [spectral_sum Y]
    simp [hall]

lemma schattenNorm_rpow (t : ℝ) (ht : 1 ≤ t) (Y : HermMat 𝕜 n) :
    (schattenNorm 𝕜 n t ht Y) ^ t = ∑ k : Fin n, |eigDesc Y k| ^ t := by
  have htpos : 0 < t := by linarith
  have hnn : 0 ≤ ∑ k : Fin n, |eigDesc Y k| ^ t :=
    Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _
  change ((∑ k : Fin n, |eigDesc Y k| ^ t) ^ (1 / t)) ^ t = _
  rw [← Real.rpow_mul hnn, one_div_mul_cancel htpos.ne', Real.rpow_one]

/-! ### Operator norm as a `RealNorm (HermMat 𝕜 n)` -/

/-- The spectral / operator norm `max_k |λ_k(Y)|` on `HermMat 𝕜 n`. -/
noncomputable def opNormHerm (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : RealNorm (HermMat 𝕜 n) where
  toFun Y := if h : 0 < n then max |eigDesc Y ⟨0, h⟩| |eigDesc Y ⟨n - 1, by omega⟩| else 0
  map_add_le' X Y := by
    by_cases h : 0 < n
    · simp only [h, ↓reduceDIte]
      have hray_le : ∀ (A : HermMat 𝕜 n) (x : EuclideanSpace 𝕜 (Fin n)), ‖x‖ = 1 →
          |rayleigh A x| ≤ max |eigDesc A ⟨0, h⟩| |eigDesc A ⟨n - 1, by omega⟩| := by
        intro A x hx1
        rw [rayleigh_spectral]
        calc |∑ k : Fin n, eigDesc A k * ‖inner 𝕜 (eigBasis A k) x‖ ^ 2|
            ≤ ∑ k : Fin n, |eigDesc A k| * ‖inner 𝕜 (eigBasis A k) x‖ ^ 2 := by
              calc _ ≤ ∑ k : Fin n, |eigDesc A k * ‖inner 𝕜 (eigBasis A k) x‖ ^ 2| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ = _ := Finset.sum_congr rfl fun k _ => by
                    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖inner 𝕜 (eigBasis A k) x‖)]
          _ ≤ ∑ k : Fin n, max |eigDesc A ⟨0, h⟩| |eigDesc A ⟨n - 1, by omega⟩| *
                ‖inner 𝕜 (eigBasis A k) x‖ ^ 2 := by
              refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have h1 : eigDesc A k ≤ eigDesc A ⟨0, h⟩ :=
                eigDesc_antitone A (show (0 : ℕ) ≤ k.1 from Nat.zero_le _)
              have h2 : eigDesc A ⟨n - 1, by omega⟩ ≤ eigDesc A k :=
                eigDesc_antitone A (show k.1 ≤ n - 1 by omega)
              rw [abs_le]
              constructor
              · linarith [neg_abs_le (eigDesc A ⟨n - 1, by omega⟩),
                  le_max_right |eigDesc A ⟨0, h⟩| |eigDesc A ⟨n - 1, by omega⟩|]
              · linarith [le_abs_self (eigDesc A ⟨0, h⟩),
                  le_max_left |eigDesc A ⟨0, h⟩| |eigDesc A ⟨n - 1, by omega⟩|]
          _ = max |eigDesc A ⟨0, h⟩| |eigDesc A ⟨n - 1, by omega⟩| := by
              rw [← Finset.mul_sum, sum_norm_sq_eigBasis, hx1, one_pow, mul_one]
      have heig_le : ∀ k : Fin n,
          |eigDesc (X + Y) k| ≤
            max |eigDesc X ⟨0, h⟩| |eigDesc X ⟨n - 1, by omega⟩| +
            max |eigDesc Y ⟨0, h⟩| |eigDesc Y ⟨n - 1, by omega⟩| := by
        intro k
        have h1 : eigDesc (X + Y) k = rayleigh (X + Y) (eigBasis (X + Y) k) := by
          rw [rayleigh_spectral, Finset.sum_eq_single k]
          · simp [(eigBasis (X + Y)).orthonormal.1 k]
          · intro j _ hne; simp [(eigBasis (X + Y)).orthonormal.2 hne]
          · intro hm; exact absurd (Finset.mem_univ k) hm
        rw [h1, rayleigh_add]
        exact (abs_add_le _ _).trans (add_le_add
          (hray_le X _ ((eigBasis (X + Y)).orthonormal.1 k))
          (hray_le Y _ ((eigBasis (X + Y)).orthonormal.1 k)))
      exact max_le (heig_le ⟨0, h⟩) (heig_le ⟨n - 1, by omega⟩)
    · simp [h]
  map_smul' c Y := by
    by_cases h : 0 < n
    · simp only [h, ↓reduceDIte]
      rcases le_or_gt 0 c with hc | hc
      · rw [eigDesc_smul_nonneg hc, eigDesc_smul_nonneg hc, abs_mul, abs_mul,
          ← mul_max_of_nonneg _ _ (abs_nonneg c)]
      · have hneg : c • Y = (-c) • (-Y) := by rw [smul_neg, neg_smul, neg_neg]
        rw [hneg, eigDesc_smul_nonneg (by linarith), eigDesc_smul_nonneg (by linarith),
          eigDesc_neg, eigDesc_neg]
        have h0 : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; simp
        have h1 : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, h⟩ := by ext; simp
        rw [h0, h1, abs_mul, abs_mul, abs_neg, abs_neg, abs_neg, max_comm,
          ← mul_max_of_nonneg _ _ (abs_nonneg c)]
    · simp [h]
  eq_zero_of_map_eq_zero' Y hY := by
    by_cases h : 0 < n
    · simp only [h, ↓reduceDIte] at hY
      have h0 : eigDesc Y ⟨0, h⟩ = 0 := by
        have : |eigDesc Y ⟨0, h⟩| ≤ 0 := (le_max_left _ _).trans_eq hY
        exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
      have h1 : eigDesc Y ⟨n - 1, by omega⟩ = 0 := by
        have : |eigDesc Y ⟨n - 1, by omega⟩| ≤ 0 := (le_max_right _ _).trans_eq hY
        exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
      have hall : ∀ k : Fin n, eigDesc Y k = 0 := fun k => by
        have ha : eigDesc Y k ≤ eigDesc Y ⟨0, h⟩ :=
          eigDesc_antitone Y (show (0 : ℕ) ≤ k.1 from Nat.zero_le _)
        have hb : eigDesc Y ⟨n - 1, by omega⟩ ≤ eigDesc Y k :=
          eigDesc_antitone Y (show k.1 ≤ n - 1 by omega)
        linarith
      rw [spectral_sum Y]; simp [hall]
    · have hn0 : n = 0 := by omega
      subst hn0; ext i; exact i.elim0

lemma abs_eigDesc_le_opNormHerm {n : ℕ} (Y : HermMat 𝕜 n) (k : Fin n) :
    |eigDesc Y k| ≤ opNormHerm 𝕜 n Y := by
  have h : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact k.elim0)
  change |eigDesc Y k| ≤ if h : 0 < n then max |eigDesc Y ⟨0, h⟩| |eigDesc Y ⟨n - 1, by omega⟩| else 0
  simp only [h, ↓reduceDIte]
  have h1 : eigDesc Y k ≤ eigDesc Y ⟨0, h⟩ :=
    eigDesc_antitone Y (show (0 : ℕ) ≤ k.1 from Nat.zero_le _)
  have h2 : eigDesc Y ⟨n - 1, by omega⟩ ≤ eigDesc Y k :=
    eigDesc_antitone Y (show k.1 ≤ n - 1 by omega)
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (eigDesc Y ⟨n - 1, by omega⟩),
      le_max_right |eigDesc Y ⟨0, h⟩| |eigDesc Y ⟨n - 1, by omega⟩|]
  · linarith [le_abs_self (eigDesc Y ⟨0, h⟩),
      le_max_left |eigDesc Y ⟨0, h⟩| |eigDesc Y ⟨n - 1, by omega⟩|]

end SchattenNormDef

/-! ### Exact Schatten `t`-norm distance to `B_p = sigLocus 𝕜 n m p` -/

section ExactDistances

variable {n m : ℕ}

/-- Exact Schatten `t`-norm distance from `Y` to `B_p = sigLocus 𝕜 n m p` (`p ≤ m ≤ n`). -/
theorem schatten_infDist_sigLocus_rpow (t : ℝ) (ht : 1 ≤ t) {p : ℕ} (hp : p ≤ m) (hmn : m ≤ n)
    (Y : HermMat 𝕜 n) :
    (Metric.infDist (WithNorm.ofX (schattenNorm 𝕜 n t ht) Y)
      (WithNorm.ofX (schattenNorm 𝕜 n t ht) '' sigLocus 𝕜 n m p)) ^ t =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => p ≤ k.1), (max (eigDesc Y k) 0) ^ t) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => m - p ≤ n - 1 - k.1),
        (max (-eigDesc Y k) 0) ^ t) := by
  let N := schattenNorm 𝕜 n t ht
  have htpos : 0 < t := by linarith
  have ht0 : 0 ≤ t := by linarith
  let rhs : ℝ :=
    (∑ k ∈ Finset.univ.filter (fun k : Fin n => p ≤ k.1), (max (eigDesc Y k) 0) ^ t) +
    (∑ k ∈ Finset.univ.filter (fun k : Fin n => m - p ≤ n - 1 - k.1),
      (max (-eigDesc Y k) 0) ^ t)
  have hrhs_nn : 0 ≤ rhs := add_nonneg
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (le_max_right _ _) _)
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (le_max_right _ _) _)
  have hB_nonempty : (WithNorm.ofX N '' sigLocus 𝕜 n m p).Nonempty := by
    refine ⟨WithNorm.ofX N 0, 0, ?_, rfl⟩
    simp [sigLocus, posIndex, negIndex, eigDesc_zero]
  have hlower : ∀ Z ∈ sigLocus 𝕜 n m p, rhs ≤ (N (Y - Z)) ^ t := by
    intro Z hZ
    rw [schattenNorm_rpow]
    let Spos : Finset (Fin n) := Finset.univ.filter (fun i : Fin n =>
      ∃ hi : i.1 + p < n, 0 < eigDesc Y ⟨i.1 + p, hi⟩)
    let Sneg : Finset (Fin n) := Finset.univ.filter (fun k : Fin n =>
      ∃ hk : (n - 1 - k.1) + (m - p) < n,
        eigDesc Y ⟨n - 1 - ((n - 1 - k.1) + (m - p)), by omega⟩ < 0)
    have hSpos_val : ∀ i ∈ Spos,
        ∃ hi : i.1 + p < n, 0 < eigDesc Y ⟨i.1 + p, hi⟩ ∧
          eigDesc Y ⟨i.1 + p, hi⟩ ≤ eigDesc (Y - Z) i := by
      intro i hiS
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
      obtain ⟨hi, hpos⟩ := hiS
      exact ⟨hi, hpos, weyl_sub_of_posIndex_le hZ.1 hi⟩
    have hSneg_val : ∀ k ∈ Sneg,
        ∃ hk : (n - 1 - k.1) + (m - p) < n,
          eigDesc Y ⟨n - 1 - ((n - 1 - k.1) + (m - p)), by omega⟩ < 0 ∧
          -eigDesc Y ⟨n - 1 - ((n - 1 - k.1) + (m - p)), by omega⟩ ≤ -eigDesc (Y - Z) k := by
      intro k hkS
      simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hkS
      obtain ⟨hk, hneg⟩ := hkS
      have hZneg : posIndex (-Z) ≤ m - p := by rw [posIndex_neg]; exact hZ.2
      have hw := weyl_sub_of_posIndex_le (Y := -Y) (Z := -Z) hZneg (i := n - 1 - k.1) hk
      have hsub : -Y - (-Z) = -(Y - Z) := by abel
      rw [hsub, eigDesc_neg Y, eigDesc_neg (Y - Z)] at hw
      have hk_eq : (⟨n - 1 - (n - 1 - k.1), by omega⟩ : Fin n) = k := by ext; dsimp; omega
      rw [hk_eq] at hw
      exact ⟨hk, hneg, hw⟩
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]
      intro i hiP hiN
      obtain ⟨_, h1, h2⟩ := hSpos_val i hiP
      obtain ⟨_, h3, h4⟩ := hSneg_val i hiN
      linarith
    have hsum_pos :
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => p ≤ k.1), (max (eigDesc Y k) 0) ^ t) ≤
        ∑ i ∈ Spos, |eigDesc (Y - Z) i| ^ t := by
      have hfilt :
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => p ≤ k.1), (max (eigDesc Y k) 0) ^ t) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => p ≤ k.1 ∧ 0 < eigDesc Y k),
            (eigDesc Y k) ^ t := by
        have hsub : Finset.univ.filter (fun k : Fin n => p ≤ k.1 ∧ 0 < eigDesc Y k) ⊆
            Finset.univ.filter (fun k : Fin n => p ≤ k.1) := by
          intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.1
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [max_eq_left hk.2.le]
        · intro k hk hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hnot
          have hle : eigDesc Y k ≤ 0 := not_lt.mp fun hlt => hnot ⟨hk, hlt⟩
          rw [max_eq_right hle, Real.zero_rpow htpos.ne']
      rw [hfilt]
      have hbij :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => p ≤ k.1 ∧ 0 < eigDesc Y k), (eigDesc Y k) ^ t =
          ∑ i ∈ Spos, (if hi : i.1 + p < n then (eigDesc Y ⟨i.1 + p, hi⟩) ^ t else 0) := by
        refine Finset.sum_bij (fun (k : Fin n) _ => (⟨k.1 - p, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, ?_⟩
          have heq : (⟨k.1 - p + p, by omega⟩ : Fin n) = k := by ext; dsimp; omega
          rw [heq]; exact hk.2
        · intro a ha b hb h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          ext; have := congrArg Fin.val h; dsimp at this; omega
        · intro i hi
          simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          obtain ⟨hi', hpos⟩ := hi
          refine ⟨⟨i.1 + p, hi'⟩, ?_, by ext; dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, hpos⟩
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hlt : k.1 - p + p < n := by omega
          simp only [hlt, ↓reduceDIte]
          have heq : (⟨k.1 - p + p, hlt⟩ : Fin n) = k := by ext; dsimp; omega
          rw [heq]
      rw [hbij]
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi', hpos, hle⟩ := hSpos_val i hi
      simp only [hi', ↓reduceDIte]
      exact Real.rpow_le_rpow hpos.le (hle.trans (le_abs_self _)) ht0
    have hsum_neg :
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => m - p ≤ n - 1 - k.1),
          (max (-eigDesc Y k) 0) ^ t) ≤
        ∑ k ∈ Sneg, |eigDesc (Y - Z) k| ^ t := by
      have hfilt :
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => m - p ≤ n - 1 - k.1),
            (max (-eigDesc Y k) 0) ^ t) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => m - p ≤ n - 1 - k.1 ∧ eigDesc Y k < 0),
            (-eigDesc Y k) ^ t := by
        have hsub : Finset.univ.filter (fun k : Fin n => m - p ≤ n - 1 - k.1 ∧ eigDesc Y k < 0) ⊆
            Finset.univ.filter (fun k : Fin n => m - p ≤ n - 1 - k.1) := by
          intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.1
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [max_eq_left (by linarith : 0 ≤ -eigDesc Y k)]
        · intro k hk hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hnot
          have hge : 0 ≤ eigDesc Y k := not_lt.mp fun hlt => hnot ⟨hk, hlt⟩
          rw [max_eq_right (by linarith), Real.zero_rpow htpos.ne']
      rw [hfilt]
      have hbij :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => m - p ≤ n - 1 - k.1 ∧ eigDesc Y k < 0),
            (-eigDesc Y k) ^ t =
          ∑ j ∈ Sneg, (if hj : (n - 1 - j.1) + (m - p) < n then
            (-eigDesc Y ⟨n - 1 - ((n - 1 - j.1) + (m - p)), by omega⟩) ^ t else 0) := by
        refine Finset.sum_bij (fun (k : Fin n) hk => (⟨k.1 + (m - p), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩ : Fin n))
          ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, ?_⟩
          have heq : (⟨n - 1 - (n - 1 - (k.1 + (m - p)) + (m - p)), by omega⟩ : Fin n) = k := by
            ext; dsimp; omega
          rw [heq]; exact hk.2
        · intro a _ b _ h
          ext; have := congrArg Fin.val h; dsimp at this; omega
        · intro j hj
          simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          obtain ⟨hj', hneg⟩ := hj
          refine ⟨⟨n - 1 - ((n - 1 - j.1) + (m - p)), by omega⟩, ?_, by ext; dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, hneg⟩
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hlt : n - 1 - (k.1 + (m - p)) + (m - p) < n := by omega
          simp only [hlt, ↓reduceDIte]
          have heq : (⟨n - 1 - (n - 1 - (k.1 + (m - p)) + (m - p)), by omega⟩ : Fin n) = k := by
            ext; dsimp; omega
          rw [heq]
      rw [hbij]
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hj', hneg, hle⟩ := hSneg_val j hj
      simp only [hj', ↓reduceDIte]
      exact Real.rpow_le_rpow (by linarith) (hle.trans (neg_le_abs _)) ht0
    calc rhs
        ≤ (∑ i ∈ Spos, |eigDesc (Y - Z) i| ^ t) + (∑ k ∈ Sneg, |eigDesc (Y - Z) k| ^ t) :=
          add_le_add hsum_pos hsum_neg
      _ = ∑ k ∈ Spos ∪ Sneg, |eigDesc (Y - Z) k| ^ t :=
          (Finset.sum_union hdisj).symm
      _ ≤ ∑ k : Fin n, |eigDesc (Y - Z) k| ^ t :=
          Finset.sum_le_univ_sum_of_nonneg fun k => Real.rpow_nonneg (abs_nonneg _) _
  let keep (k : Fin n) : Bool :=
    (k.1 < p && decide (0 < eigDesc Y k)) || (n - 1 - k.1 < m - p && decide (eigDesc Y k < 0))
  let Z : HermMat 𝕜 n :=
    ∑ k : Fin n, (if keep k then eigDesc Y k else 0) • rankOne (eigBasis Y k).ofLp
  have hZ_ray : ∀ x : EuclideanSpace 𝕜 (Fin n),
      rayleigh Z x = ∑ k : Fin n, (if keep k then eigDesc Y k else 0) *
        ‖inner 𝕜 (eigBasis Y k) x‖ ^ 2 := by
    intro x
    have hsum : ∀ (s : Finset (Fin n)),
        rayleigh (∑ k ∈ s, (if keep k then eigDesc Y k else 0) • rankOne (eigBasis Y k).ofLp) x =
        ∑ k ∈ s, (if keep k then eigDesc Y k else 0) * ‖inner 𝕜 (eigBasis Y k) x‖ ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [rayleigh]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, rayleigh_add, ih, rayleigh_smul,
          rayleigh_rankOne]
        congr 2
        have : star (eigBasis Y a).ofLp ⬝ᵥ x.ofLp = inner 𝕜 (eigBasis Y a) x := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rw [this]
    exact hsum Finset.univ
  have hZ_mem : Z ∈ sigLocus 𝕜 n m p := by
    constructor
    · rw [posIndex_le_iff_exists_nonpos_subspace]
      let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => p ≤ k.1)
      let W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
        Submodule.span 𝕜 ((fun j => eigBasis Y j) '' (S : Set (Fin n)))
      have hW_dim : Module.finrank 𝕜 W = n - p := by
        rw [finrank_span_onb]
        by_cases hpn : p < n
        · have : S = Finset.Ici ⟨p, hpn⟩ := by ext j; simp [S, Fin.le_def]
          rw [this, Fin.card_Ici]
        · have : S = ∅ := by ext j; simp [S]; omega
          rw [this, Finset.card_empty]; omega
      refine ⟨W, hW_dim.ge, fun x hx => ?_⟩
      rw [hZ_ray]
      refine Finset.sum_nonpos fun k _ => ?_
      by_cases hk : p ≤ k.1
      · have hle : (if keep k then eigDesc Y k else 0) ≤ 0 := by
          by_cases hkp : keep k = true
          · simp only [hkp, ↓reduceIte]
            simp only [keep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hkp
            rcases hkp with ⟨hlt, _⟩ | ⟨_, hneg⟩
            · omega
            · exact hneg.le
          · simp [hkp]
        exact mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
      · have hnot : k ∉ S := by simp [S]; omega
        simp [inner_eq_zero_of_mem_span_onb hx hnot]
    · rw [← posIndex_neg, posIndex_le_iff_exists_nonpos_subspace]
      let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => m - p ≤ n - 1 - k.1)
      let W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
        Submodule.span 𝕜 ((fun j => eigBasis Y j) '' (S : Set (Fin n)))
      have hW_dim : Module.finrank 𝕜 W = n - (m - p) := by
        rw [finrank_span_onb]
        by_cases hq : m - p < n
        · have : S = Finset.Iic ⟨n - 1 - (m - p), by omega⟩ := by
            ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
              Fin.le_def]; omega
          rw [this, Fin.card_Iic]; dsimp; omega
        · have : S = ∅ := by ext j; simp [S]; omega
          rw [this, Finset.card_empty]; omega
      refine ⟨W, hW_dim.ge, fun x hx => ?_⟩
      rw [rayleigh_neg, hZ_ray, neg_nonpos]
      refine Finset.sum_nonneg fun k _ => ?_
      by_cases hk : m - p ≤ n - 1 - k.1
      · have hge : 0 ≤ (if keep k then eigDesc Y k else 0) := by
          by_cases hkp : keep k = true
          · simp only [hkp, ↓reduceIte]
            simp only [keep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hkp
            rcases hkp with ⟨_, hpos⟩ | ⟨hlt, _⟩
            · exact hpos.le
            · omega
          · simp [hkp]
        exact mul_nonneg hge (sq_nonneg _)
      · have hnot : k ∉ S := by simp [S]; omega
        simp [inner_eq_zero_of_mem_span_onb hx hnot]
  have hupper : (N (Y - Z)) ^ t ≤ rhs := by
    let d : Fin n → ℝ := fun k => if keep k then 0 else eigDesc Y k
    rw [schattenNorm_rpow]
    have hray_YZ : ∀ x : EuclideanSpace 𝕜 (Fin n),
        rayleigh (Y - Z) x = ∑ k : Fin n, d k * ‖inner 𝕜 (eigBasis Y k) x‖ ^ 2 := by
      intro x
      rw [rayleigh_sub, rayleigh_spectral, hZ_ray, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkp : keep k = true <;> simp [d, hkp]
    have hsum_d : ∑ i : Fin n, |eigDesc (Y - Z) i| ^ t ≤ ∑ k : Fin n, |d k| ^ t := by
      have hrow : ∀ i : Fin n,
          |eigDesc (Y - Z) i| ^ t ≤
            ∑ k : Fin n, ‖inner 𝕜 (eigBasis Y k) (eigBasis (Y - Z) i)‖ ^ 2 * |d k| ^ t := by
        intro i
        have hi : eigDesc (Y - Z) i = rayleigh (Y - Z) (eigBasis (Y - Z) i) := by
          rw [rayleigh_spectral, Finset.sum_eq_single i]
          · simp [(eigBasis (Y - Z)).orthonormal.1 i]
          · intro j _ hne; simp [(eigBasis (Y - Z)).orthonormal.2 hne]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hi, hray_YZ]
        have habs : |∑ k : Fin n, d k * ‖inner 𝕜 (eigBasis Y k) (eigBasis (Y - Z) i)‖ ^ 2| ≤
            ∑ k : Fin n, ‖inner 𝕜 (eigBasis Y k) (eigBasis (Y - Z) i)‖ ^ 2 * |d k| := by
          calc _ ≤ ∑ k : Fin n, |d k * ‖inner 𝕜 (eigBasis Y k) (eigBasis (Y - Z) i)‖ ^ 2| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = _ := Finset.sum_congr rfl fun k _ => by
                rw [abs_mul, abs_of_nonneg (sq_nonneg ‖inner 𝕜 (eigBasis Y k) (eigBasis (Y - Z) i)‖),
                  mul_comm]
        have hw_sum : ∑ k : Fin n, ‖inner 𝕜 (eigBasis Y k) (eigBasis (Y - Z) i)‖ ^ 2 = 1 := by
          rw [sum_norm_sq_eigBasis, (eigBasis (Y - Z)).orthonormal.1 i, one_pow]
        have hconv := (convexOn_rpow ht).map_sum_le (t := Finset.univ)
          (w := fun k => ‖inner 𝕜 (eigBasis Y k) (eigBasis (Y - Z) i)‖ ^ 2)
          (p := fun k => |d k|)
          (fun _ _ => sq_nonneg _) hw_sum (fun _ _ => abs_nonneg _)
        calc _ ≤ (∑ k : Fin n, ‖inner 𝕜 (eigBasis Y k) (eigBasis (Y - Z) i)‖ ^ 2 * |d k|) ^ t :=
              Real.rpow_le_rpow (abs_nonneg _) habs ht0
          _ ≤ _ := by simpa [smul_eq_mul] using hconv
      calc ∑ i : Fin n, |eigDesc (Y - Z) i| ^ t
          ≤ ∑ i : Fin n, ∑ k : Fin n, ‖inner 𝕜 (eigBasis Y k) (eigBasis (Y - Z) i)‖ ^ 2 * |d k| ^ t :=
            Finset.sum_le_sum fun i _ => hrow i
        _ = ∑ k : Fin n, (∑ i : Fin n, ‖inner 𝕜 (eigBasis Y k) (eigBasis (Y - Z) i)‖ ^ 2) * |d k| ^ t := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
        _ = ∑ k : Fin n, |d k| ^ t := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hcol : ∑ i : Fin n, ‖inner 𝕜 (eigBasis Y k) (eigBasis (Y - Z) i)‖ ^ 2 = 1 := by
              have h1 : ∀ i, ‖inner 𝕜 (eigBasis Y k) (eigBasis (Y - Z) i)‖ =
                  ‖inner 𝕜 (eigBasis (Y - Z) i) (eigBasis Y k)‖ :=
                fun i => by rw [← inner_conj_symm, RCLike.norm_conj]
              simp_rw [h1]
              have h2 := (eigBasis (Y - Z)).sum_sq_norm_inner_right (eigBasis Y k)
              rw [(eigBasis Y).orthonormal.1 k, one_pow] at h2
              exact h2
            rw [hcol, one_mul]
    have hd_eq : ∑ k : Fin n, |d k| ^ t = rhs := by
      dsimp only [rhs]
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases lt_trichotomy (eigDesc Y k) 0 with hneg | hzero | hpos
      · have h1 : (if p ≤ k.1 then (max (eigDesc Y k) 0) ^ t else 0) = 0 := by
          split_ifs <;> simp [max_eq_right hneg.le, Real.zero_rpow htpos.ne']
        rw [h1, zero_add]
        by_cases hq : m - p ≤ n - 1 - k.1
        · have hkp : keep k = false := by
            simp only [keep, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact ⟨Or.inr (not_lt.mpr hneg.le), Or.inl (by omega)⟩
          simp [d, hkp, hq, abs_of_neg hneg, max_eq_left (by linarith : 0 ≤ -eigDesc Y k)]
        · have hkp : keep k = true := by
            simp only [keep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inr ⟨by omega, hneg⟩
          simp [d, hkp, hq, Real.zero_rpow htpos.ne']
      · have h1 : (if p ≤ k.1 then (max (eigDesc Y k) 0) ^ t else 0) = 0 := by
          split_ifs <;> simp [hzero, Real.zero_rpow htpos.ne']
        have h2 : (if m - p ≤ n - 1 - k.1 then (max (-eigDesc Y k) 0) ^ t else 0) = 0 := by
          split_ifs <;> simp [hzero, Real.zero_rpow htpos.ne']
        rw [h1, h2, add_zero]
        by_cases hkp : keep k = true <;> simp [d, hkp, hzero, Real.zero_rpow htpos.ne']
      · have h2 : (if m - p ≤ n - 1 - k.1 then (max (-eigDesc Y k) 0) ^ t else 0) = 0 := by
          split_ifs <;> simp [max_eq_right (by linarith : -eigDesc Y k ≤ 0), Real.zero_rpow htpos.ne']
        rw [h2, add_zero]
        by_cases hpk : p ≤ k.1
        · have hkp : keep k = false := by
            simp only [keep, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact ⟨Or.inl (by omega), Or.inr (not_lt.mpr hpos.le)⟩
          simp [d, hkp, hpk, abs_of_pos hpos, max_eq_left hpos.le]
        · have hkp : keep k = true := by
            simp only [keep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inl ⟨by omega, hpos⟩
          simp [d, hkp, hpk, Real.zero_rpow htpos.ne']
    exact hsum_d.trans_eq hd_eq
  have hinf_le : Metric.infDist (WithNorm.ofX N Y) (WithNorm.ofX N '' sigLocus 𝕜 n m p) ≤
      rhs ^ (1 / t) := by
    calc Metric.infDist (WithNorm.ofX N Y) (WithNorm.ofX N '' sigLocus 𝕜 n m p)
        ≤ dist (WithNorm.ofX N Y) (WithNorm.ofX N Z) :=
          Metric.infDist_le_dist_of_mem ⟨Z, hZ_mem, rfl⟩
      _ = N (Y - Z) := WithNorm.dist_eq N _ _
      _ = ((N (Y - Z)) ^ t) ^ (1 / t) := by
          rw [← Real.rpow_mul (N.nonneg _), mul_one_div_cancel htpos.ne', Real.rpow_one]
      _ ≤ rhs ^ (1 / t) := Real.rpow_le_rpow (Real.rpow_nonneg (N.nonneg _) _) hupper (by positivity)
  have hinf_ge : rhs ^ (1 / t) ≤
      Metric.infDist (WithNorm.ofX N Y) (WithNorm.ofX N '' sigLocus 𝕜 n m p) := by
    rw [Metric.le_infDist hB_nonempty]
    rintro _ ⟨Z, hZ, rfl⟩
    rw [WithNorm.dist_eq N]
    calc rhs ^ (1 / t)
        ≤ ((N (Y - Z)) ^ t) ^ (1 / t) := Real.rpow_le_rpow hrhs_nn (hlower Z hZ) (by positivity)
      _ = N (Y - Z) := by
          rw [← Real.rpow_mul (N.nonneg _), mul_one_div_cancel htpos.ne', Real.rpow_one]
  have hinf_eq : Metric.infDist (WithNorm.ofX N Y) (WithNorm.ofX N '' sigLocus 𝕜 n m p) =
      rhs ^ (1 / t) := le_antisymm hinf_le hinf_ge
  rw [hinf_eq, ← Real.rpow_mul hrhs_nn, one_div_mul_cancel htpos.ne', Real.rpow_one]

end ExactDistances

/-! ### Exact `W_inf`, `W_1`, operator norm, and universal norm-robustness (§2 of `SYMMETRIC.md`) -/

section MenuErrorsSection2

variable {n m : ℕ}

/-- Helper: `WithNorm.toX N` is continuous (via norm equivalence on finite-dimensional `HermMat 𝕜 n`). -/
lemma continuous_toX_herm (N : RealNorm (HermMat 𝕜 n)) : Continuous (WithNorm.toX N) := by
  obtain ⟨c, _, hc, _, hequiv⟩ := RealNorm.equiv_ambient N
  refine Metric.continuous_iff.mpr fun x ε hε => ?_
  refine ⟨c * ε, mul_pos hc hε, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have h1 : c * ‖WithNorm.toX N y - WithNorm.toX N x‖ ≤ N (WithNorm.toX N y - WithNorm.toX N x) :=
    (hequiv _).1
  have h2 : N (WithNorm.toX N y - WithNorm.toX N x) = ‖y - x‖ := rfl
  rw [h2] at h1
  nlinarith

lemma isClosed_image_ofX_herm (N : RealNorm (HermMat 𝕜 n)) {S : Set (HermMat 𝕜 n)}
    (hS : IsClosed S) : IsClosed (WithNorm.ofX N '' S) := by
  have hpre : WithNorm.ofX N '' S = (WithNorm.toX N) ⁻¹' S := by
    ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hy => ⟨WithNorm.toX N y, hy, rfl⟩⟩
  rw [hpre]
  exact hS.preimage (continuous_toX_herm N)

lemma mem_sphere_ofX_iff (N : RealNorm (HermMat 𝕜 n)) (Y : HermMat 𝕜 n) :
    WithNorm.ofX N Y ∈ Metric.sphere (0 : WithNorm N) 1 ↔ N Y = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, WithNorm.norm_eq]
  rfl

/-- Strategy family `p ↦ sigLocus 𝕜 n m p` indexed by `Fin (m + 1)`. -/
def sigFamily (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) : Fin (m + 1) → Set (HermMat 𝕜 n) :=
  fun p => sigLocus 𝕜 n m p.1

lemma iUnion_sigFamily_eq_rankLocus :
    (⋃ p : Fin (m + 1), sigFamily 𝕜 n m p) = rankLocus 𝕜 n m := by
  ext Y
  simp only [Set.mem_iUnion, sigFamily, sigLocus, rankLocus, Set.mem_ofPred_eq,
    ← posIndex_add_negIndex_eq_rank]
  constructor
  · rintro ⟨p, h1, h2⟩; have := p.2; omega
  · intro h; exact ⟨⟨posIndex Y, by omega⟩, le_rfl, by dsimp; omega⟩

lemma globalClosure_sigFamily_norm (N : RealNorm (HermMat 𝕜 n)) :
    globalClosure (fun p : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m p) =
      WithNorm.ofX N '' rankLocus 𝕜 n m := by
  unfold globalClosure
  rw [← Set.image_iUnion, iUnion_sigFamily_eq_rankLocus]
  exact (isClosed_image_ofX_herm N (isClosed_rankLocus m)).closure_eq

/-- Averaging lemma: for any nonnegative `f : Fin n → ℝ` and `k ≤ n`, there exists a `k`-element
subset `S ⊆ Fin n` whose sum is at least `(k / n) * ∑ i, f i`. -/
private lemma exists_subset_card_sum_ge {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) {k : ℕ} (hk : k ≤ n) :
    ∃ S : Finset (Fin n), S.card = k ∧
      (k : ℝ) * (∑ i : Fin n, f i) ≤ (n : ℝ) * (∑ i ∈ S, f i) := by
  by_cases hn0 : n = 0
  · subst hn0; have hk0 : k = 0 := by omega
    subst hk0; exact ⟨∅, by simp, by simp⟩
  by_cases hk0 : k = 0
  · subst hk0; exact ⟨∅, by simp, by simp⟩
  let P := (Finset.univ : Finset (Fin n)).powersetCard k
  have hP_ne : P.Nonempty := by
    have hcard : 0 < P.card := by
      simp [P, Finset.card_powersetCard, Nat.choose_pos hk]
    exact Finset.card_pos.mp hcard
  have hcard_filter : ∀ i : Fin n, (P.filter (fun S => i ∈ S)).card = Nat.choose (n - 1) (k - 1) := by
    intro i
    have hbij : (P.filter (fun S => i ∈ S)).card =
        ((Finset.univ.erase i : Finset (Fin n)).powersetCard (k - 1)).card := by
      refine Finset.card_bij (fun S _ => S.erase i) ?_ ?_ ?_
      · intro S hS
        simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        simp only [Finset.mem_powersetCard]
        exact ⟨Finset.erase_subset_erase i (Finset.subset_univ S), by rw [Finset.card_erase_of_mem hS.2, hS.1]⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        simp only [Finset.mem_filter] at hS₁ hS₂
        have := congrArg (fun T => insert i T) hEq
        rwa [Finset.insert_erase hS₁.2, Finset.insert_erase hS₂.2] at this
      · intro T hT
        simp only [Finset.mem_powersetCard] at hT
        have hiT : i ∉ T := fun h => (Finset.notMem_erase i Finset.univ) (hT.1 h)
        refine ⟨insert i T, ?_, Finset.erase_insert hiT⟩
        simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_insert_self, and_true]
        rw [Finset.card_insert_of_notMem hiT, hT.2]; omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hdouble : ∑ S ∈ P, ∑ i ∈ S, f i = (Nat.choose (n - 1) (k - 1) : ℝ) * ∑ i : Fin n, f i := by
    have h1 : ∑ S ∈ P, ∑ i ∈ S, f i =
        ∑ i : Fin n, ((P.filter (fun S => i ∈ S)).card : ℝ) * f i := by
      trans (∑ S ∈ P, ∑ i : Fin n, if i ∈ S then f i else 0)
      · refine Finset.sum_congr rfl fun S _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [hcard_filter i]
  obtain ⟨S₀, hS₀P, hmax⟩ := P.exists_max_image (fun S => ∑ i ∈ S, f i) hP_ne
  have hle_sum : ∑ S ∈ P, ∑ i ∈ S, f i ≤ (P.card : ℝ) * ∑ i ∈ S₀, f i := by
    calc ∑ S ∈ P, ∑ i ∈ S, f i
        ≤ ∑ _S ∈ P, ∑ i ∈ S₀, f i := Finset.sum_le_sum fun S hS => hmax S hS
      _ = (P.card : ℝ) * ∑ i ∈ S₀, f i := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hdouble] at hle_sum
  have hPcard : P.card = Nat.choose n k := by simp [P, Finset.card_powersetCard]
  rw [hPcard] at hle_sum
  have hchoose_nat : k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
    have h1 : ∑ S ∈ P, S.card = k * P.card := by
      calc ∑ S ∈ P, S.card = ∑ _S ∈ P, k := Finset.sum_congr rfl fun S hS => (Finset.mem_powersetCard.mp hS).2
        _ = P.card * k := by rw [Finset.sum_const, smul_eq_mul]
        _ = k * P.card := mul_comm _ _
    have h2 : ∑ S ∈ P, S.card = ∑ i : Fin n, (P.filter (fun S => i ∈ S)).card := by
      trans (∑ S ∈ P, ∑ i : Fin n, if i ∈ S then 1 else 0)
      · refine Finset.sum_congr rfl fun S _ => by simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by simp
    rw [hPcard] at h1
    rw [← h1, h2]
    simp [hcard_filter]
  have hchoose_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hchoose_r : (k : ℝ) * (Nat.choose n k : ℝ) = (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) := by
    exact_mod_cast hchoose_nat
  refine ⟨S₀, (Finset.mem_powersetCard.mp hS₀P).2, ?_⟩
  have hmul : (Nat.choose n k : ℝ) * ((k : ℝ) * ∑ i : Fin n, f i) ≤
      (Nat.choose n k : ℝ) * ((n : ℝ) * ∑ i ∈ S₀, f i) := by
    calc (Nat.choose n k : ℝ) * ((k : ℝ) * ∑ i : Fin n, f i)
        = (n : ℝ) * ((Nat.choose (n - 1) (k - 1) : ℝ) * ∑ i : Fin n, f i) := by
          linear_combination (∑ i : Fin n, f i) * hchoose_r
      _ ≤ (n : ℝ) * ((Nat.choose n k : ℝ) * ∑ i ∈ S₀, f i) :=
          mul_le_mul_of_nonneg_left hle_sum (Nat.cast_nonneg n)
      _ = (Nat.choose n k : ℝ) * ((n : ℝ) * ∑ i ∈ S₀, f i) := by ring
  exact le_of_mul_le_mul_left hmul hchoose_pos

/-- Top-prefix dominance for antitone nonnegative functions. -/
private lemma sum_subset_le_sum_lt_of_antitone {g : Fin n → ℝ} (hg_anti : Antitone g)
    (hg_nn : ∀ i, 0 ≤ g i) {T : Finset (Fin n)} {p : ℕ} (hT : T.card ≤ p) :
    ∑ i ∈ T, g i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < p), g i := by
  let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < p)
  by_cases hpn : p ≤ n
  · have hPcard : P.card = p := by
      conv_rhs => rw [← Finset.card_fin p]
      refine Finset.card_bij (fun (i : Fin n) hi => (⟨i.1, by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi⟩ : Fin p))
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b _
        refine ⟨⟨b.1, by omega⟩, ?_, by ext; rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact b.2
    have hsplit_T : ∑ i ∈ T, g i = ∑ i ∈ T \ P, g i + ∑ i ∈ T ∩ P, g i := by
      have h := Finset.sum_sdiff (s₁ := T ∩ P) (s₂ := T) Finset.inter_subset_left (f := g)
      have hdiff : T \ (T ∩ P) = T \ P := by ext x; simp
      rw [hdiff] at h; exact h.symm
    have hsplit_P : ∑ i ∈ P, g i = ∑ i ∈ P \ T, g i + ∑ i ∈ P ∩ T, g i := by
      have h := Finset.sum_sdiff (s₁ := P ∩ T) (s₂ := P) Finset.inter_subset_left (f := g)
      have hdiff : P \ (P ∩ T) = P \ T := by ext x; simp
      rw [hdiff] at h; exact h.symm
    change ∑ i ∈ T, g i ≤ ∑ i ∈ P, g i
    rw [hsplit_T, hsplit_P, Finset.inter_comm P T]
    have hcard_le : (T \ P).card ≤ (P \ T).card := by
      have h1 := Finset.card_sdiff_add_card_inter T P
      have h2 := Finset.card_sdiff_add_card_inter P T
      rw [Finset.inter_comm P T] at h2
      omega
    suffices hdiff : ∑ i ∈ T \ P, g i ≤ ∑ j ∈ P \ T, g j by linarith
    by_cases hempty : (T \ P).Nonempty
    · have hp_lt : p < n := by
        obtain ⟨i, hi⟩ := hempty
        have hiP : i ∉ P := (Finset.mem_sdiff.mp hi).2
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiP
        omega
      let c : ℝ := g ⟨p, hp_lt⟩
      calc ∑ i ∈ T \ P, g i
          ≤ ∑ _i ∈ T \ P, c := Finset.sum_le_sum fun i hi => by
            have hiP : i ∉ P := (Finset.mem_sdiff.mp hi).2
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiP
            exact hg_anti (show (⟨p, hp_lt⟩ : Fin n) ≤ i from hiP)
        _ = ((T \ P).card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((P \ T).card : ℝ) * c :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (hg_nn _)
        _ = ∑ _j ∈ P \ T, c := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ P \ T, g j := Finset.sum_le_sum fun j hj => by
            have hjP : j ∈ P := (Finset.mem_sdiff.mp hj).1
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hjP
            exact hg_anti (show j ≤ ⟨p, hp_lt⟩ by exact le_of_lt hjP)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty]
      exact Finset.sum_nonneg fun j _ => hg_nn j
  · have hPuniv : P = Finset.univ := by
      ext i; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    change ∑ i ∈ T, g i ≤ ∑ i ∈ P, g i
    rw [hPuniv]
    exact Finset.sum_le_univ_sum_of_nonneg hg_nn

/-- Key bound connecting any subset `S ⊆ Fin n` of retained eigenvalues to `infDist(Y, B_p)^t`. -/
lemma schatten_infDist_sigLocus_rpow_le_compl (t : ℝ) (ht : 1 ≤ t) {p : ℕ} (hp : p ≤ m)
    (hmn : m ≤ n) (Y : HermMat 𝕜 n) (S : Finset (Fin n))
    (hSpos : (S.filter (fun k => 0 < eigDesc Y k)).card ≤ p)
    (hSneg : (S.filter (fun k => eigDesc Y k < 0)).card ≤ m - p) :
    (Metric.infDist (WithNorm.ofX (schattenNorm 𝕜 n t ht) Y)
      (WithNorm.ofX (schattenNorm 𝕜 n t ht) '' sigLocus 𝕜 n m p)) ^ t ≤
      (schattenNorm 𝕜 n t ht Y) ^ t - ∑ k ∈ S, |eigDesc Y k| ^ t := by
  have htpos : 0 < t := by linarith
  have ht0 : 0 ≤ t := by linarith
  rw [schatten_infDist_sigLocus_rpow t ht hp hmn Y, schattenNorm_rpow]
  have htotal : ∑ k : Fin n, |eigDesc Y k| ^ t =
      (∑ k : Fin n, (max (eigDesc Y k) 0) ^ t) + (∑ k : Fin n, (max (-eigDesc Y k) 0) ^ t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy (eigDesc Y k) 0 with hneg | hzero | hpos
    · rw [abs_of_neg hneg, max_eq_right hneg.le, max_eq_left (by linarith),
        Real.zero_rpow htpos.ne', zero_add]
    · simp [hzero, Real.zero_rpow htpos.ne']
    · rw [abs_of_pos hpos, max_eq_left hpos.le, max_eq_right (by linarith),
        Real.zero_rpow htpos.ne', add_zero]
  have hpos_split : ∑ k : Fin n, (max (eigDesc Y k) 0) ^ t =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < p), (max (eigDesc Y k) 0) ^ t) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => p ≤ k.1), (max (eigDesc Y k) 0) ^ t) := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun k : Fin n => k.1 < p) (fun k => (max (eigDesc Y k) 0) ^ t)
    rw [← h]; congr 2; ext k; simp [not_lt]
  have hneg_split : ∑ k : Fin n, (max (-eigDesc Y k) 0) ^ t =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => n - 1 - k.1 < m - p), (max (-eigDesc Y k) 0) ^ t) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => m - p ≤ n - 1 - k.1), (max (-eigDesc Y k) 0) ^ t) := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun k : Fin n => n - 1 - k.1 < m - p) (fun k => (max (-eigDesc Y k) 0) ^ t)
    rw [← h]; congr 2; ext k; simp [not_lt]
  have hS_split : ∑ k ∈ S, |eigDesc Y k| ^ t =
      (∑ k ∈ S.filter (fun k => 0 < eigDesc Y k), (max (eigDesc Y k) 0) ^ t) +
      (∑ k ∈ S.filter (fun k => eigDesc Y k < 0), (max (-eigDesc Y k) 0) ^ t) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy (eigDesc Y k) 0 with hneg | hzero | hpos
    · simp [not_lt.mpr hneg.le, hneg, abs_of_neg hneg, max_eq_left (by linarith : 0 ≤ -eigDesc Y k)]
    · simp [hzero, Real.zero_rpow htpos.ne']
    · simp [hpos, not_lt.mpr hpos.le, abs_of_pos hpos, max_eq_left hpos.le]
  have hdom_pos :
      ∑ k ∈ S.filter (fun k => 0 < eigDesc Y k), (max (eigDesc Y k) 0) ^ t ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < p), (max (eigDesc Y k) 0) ^ t := by
    refine sum_subset_le_sum_lt_of_antitone (g := fun k => (max (eigDesc Y k) 0) ^ t)
      (fun a b hab => Real.rpow_le_rpow (le_max_right _ _)
        (max_le_max_right 0 (eigDesc_antitone Y hab)) ht0)
      (fun _ => Real.rpow_nonneg (le_max_right _ _) _) hSpos
  have hdom_neg :
      ∑ k ∈ S.filter (fun k => eigDesc Y k < 0), (max (-eigDesc Y k) 0) ^ t ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => n - 1 - k.1 < m - p), (max (-eigDesc Y k) 0) ^ t := by
    let rev : Fin n ≃ Fin n :=
      { toFun := fun k => ⟨n - 1 - k.1, by omega⟩
        invFun := fun k => ⟨n - 1 - k.1, by omega⟩
        left_inv := fun k => by ext; dsimp; omega
        right_inv := fun k => by ext; dsimp; omega }
    let g : Fin n → ℝ := fun k => (max (-eigDesc Y (rev k)) 0) ^ t
    have hg_anti : Antitone g := fun a b hab => by
      refine Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 ?_) ht0
      have hrev : rev b ≤ rev a := by show n - 1 - b.1 ≤ n - 1 - a.1; omega
      linarith [eigDesc_antitone Y hrev]
    let T' : Finset (Fin n) := (S.filter (fun k => eigDesc Y k < 0)).map rev.toEmbedding
    have hT'_card : T'.card ≤ m - p := by simp [T', hSneg]
    have h1 := sum_subset_le_sum_lt_of_antitone hg_anti
      (fun _ => Real.rpow_nonneg (le_max_right _ _) _) hT'_card
    have hlhs : ∑ k ∈ T', g k = ∑ k ∈ S.filter (fun k => eigDesc Y k < 0), (max (-eigDesc Y k) 0) ^ t := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun k _ => by have hrr : rev (rev k) = k := Fin.ext (by dsimp [rev]; omega); simp [g, hrr]
    have hrhs : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < m - p), g k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => n - 1 - k.1 < m - p), (max (-eigDesc Y k) 0) ^ t := by
      refine Finset.sum_bij (fun k _ => rev k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, rev] at hk ⊢; dsimp; omega
      · intro a _ b _ h; exact rev.injective h
      · intro b hb
        refine ⟨rev b, ?_, rev.apply_symm_apply b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, rev] at hb ⊢
        change n - 1 - b.1 < m - p; exact hb
      · intro k _; rfl
    linarith
  linarith

/-- **Section 2, Exact `W_inf` in Schatten `t`-norm**:
For `1 ≤ m ≤ n` and `1 ≤ t < ∞`, `(W_inf)^t = 1 - m / n` on the Schatten `t`-norm unit sphere. -/
theorem schatten_W_inf_rpow (t : ℝ) (ht : 1 ≤ t) (hn : 0 < n) (hmn : m ≤ n) :
    (WithNorm.W_inf_norm (schattenNorm 𝕜 n t ht) (sigFamily 𝕜 n m)) ^ t =
      1 - (m : ℝ) / (n : ℝ) := by
  let N := schattenNorm 𝕜 n t ht
  have htpos : 0 < t := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hval_nn : 0 ≤ 1 - (m : ℝ) / (n : ℝ) := by
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    rw [sub_nonneg, div_le_one hn_pos]; exact this
  let c0 : ℝ := ((n : ℝ) ^ (1 / t))⁻¹
  have hc0_pos : 0 < c0 := inv_pos.mpr (Real.rpow_pos_of_pos hn_pos _)
  let Y0 : HermMat 𝕜 n := HermMat.diag (fun _ => c0)
  have hY0_norm : N Y0 = 1 := by
    have hpow : (N Y0) ^ t = 1 := by
      rw [schattenNorm_rpow]
      have hconst : ∀ k : Fin n, eigDesc Y0 k = c0 := fun k =>
        eigDesc_diag_of_antitone (fun _ _ _ => le_rfl) k
      simp_rw [hconst, abs_of_pos hc0_pos]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Real.inv_rpow (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le, one_div_mul_cancel htpos.ne', Real.rpow_one,
        mul_inv_cancel₀ hn_pos.ne']
    calc N Y0 = ((N Y0) ^ t) ^ (1 / t) := by
          rw [← Real.rpow_mul (N.nonneg Y0), mul_one_div_cancel htpos.ne', Real.rpow_one]
      _ = 1 := by rw [hpow, Real.one_rpow]
  have hY0_mem : WithNorm.ofX N Y0 ∈ Metric.sphere (0 : WithNorm N) 1 :=
    (mem_sphere_ofX_iff N Y0).mpr hY0_norm
  have hupper : ∀ x ∈ Metric.sphere (0 : WithNorm N) 1,
      Metric.infDist x (globalClosure (fun p : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m p)) ≤
        (1 - (m : ℝ) / (n : ℝ)) ^ (1 / t) := by
    intro x hx
    rw [globalClosure_sigFamily_norm]
    let Y : HermMat 𝕜 n := WithNorm.toX N x
    have hY_norm : N Y = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right, WithNorm.norm_eq] using hx
    have hY_rpow : ∑ k : Fin n, |eigDesc Y k| ^ t = 1 := by
      rw [← schattenNorm_rpow t ht Y, hY_norm, Real.one_rpow]
    obtain ⟨S, hScard, hSsum⟩ := exists_subset_card_sum_ge
      (f := fun k : Fin n => |eigDesc Y k| ^ t) (fun _ => Real.rpow_nonneg (abs_nonneg _) _) hmn
    rw [hY_rpow, mul_one] at hSsum
    have hSge : (m : ℝ) / (n : ℝ) ≤ ∑ k ∈ S, |eigDesc Y k| ^ t := by
      rw [div_le_iff₀ hn_pos]; linarith
    let p : ℕ := (S.filter (fun k => 0 < eigDesc Y k)).card
    have hp_le : p ≤ m := (Finset.card_filter_le _ _).trans_eq hScard
    have hneg_le : (S.filter (fun k => eigDesc Y k < 0)).card ≤ m - p := by
      have hdisj : Disjoint (S.filter (fun k => 0 < eigDesc Y k))
          (S.filter (fun k => eigDesc Y k < 0)) := by
        rw [Finset.disjoint_filter]; intro k _ h1 h2; linarith
      have hunion : (S.filter (fun k => 0 < eigDesc Y k)) ∪
          (S.filter (fun k => eigDesc Y k < 0)) ⊆ S :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard := (Finset.card_union_of_disjoint hdisj).symm.trans_le
        ((Finset.card_le_card hunion).trans_eq hScard)
      omega
    have hdist_le : Metric.infDist x (WithNorm.ofX N '' rankLocus 𝕜 n m) ≤
        Metric.infDist (WithNorm.ofX N Y) (WithNorm.ofX N '' sigLocus 𝕜 n m p) := by
      have hsub : WithNorm.ofX N '' sigLocus 𝕜 n m p ⊆ WithNorm.ofX N '' rankLocus 𝕜 n m := by
        refine Set.image_mono fun Z hZ => ?_
        simp only [sigLocus, rankLocus, Set.mem_ofPred_eq, ← posIndex_add_negIndex_eq_rank] at hZ ⊢
        omega
      have hne : (WithNorm.ofX N '' sigLocus 𝕜 n m p).Nonempty :=
        ⟨WithNorm.ofX N 0, 0, by simp [sigLocus, posIndex, negIndex, eigDesc_zero], rfl⟩
      exact Metric.infDist_le_infDist_of_subset hsub hne
    have hrpow_le : (Metric.infDist (WithNorm.ofX N Y) (WithNorm.ofX N '' sigLocus 𝕜 n m p)) ^ t ≤
        1 - (m : ℝ) / (n : ℝ) := by
      have h1 := schatten_infDist_sigLocus_rpow_le_compl t ht hp_le hmn Y S le_rfl hneg_le
      rw [hY_norm, Real.one_rpow] at h1
      linarith
    calc Metric.infDist x (WithNorm.ofX N '' rankLocus 𝕜 n m)
        ≤ Metric.infDist (WithNorm.ofX N Y) (WithNorm.ofX N '' sigLocus 𝕜 n m p) := hdist_le
      _ = ((Metric.infDist (WithNorm.ofX N Y) (WithNorm.ofX N '' sigLocus 𝕜 n m p)) ^ t) ^ (1 / t) := by
          rw [← Real.rpow_mul Metric.infDist_nonneg, mul_one_div_cancel htpos.ne', Real.rpow_one]
      _ ≤ (1 - (m : ℝ) / (n : ℝ)) ^ (1 / t) :=
          Real.rpow_le_rpow (Real.rpow_nonneg Metric.infDist_nonneg _) hrpow_le (by positivity)
  have hlower : (1 - (m : ℝ) / (n : ℝ)) ^ (1 / t) ≤
      Metric.infDist (WithNorm.ofX N Y0)
        (globalClosure (fun p : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m p)) := by
    rw [globalClosure_sigFamily_norm]
    have hne : (WithNorm.ofX N '' rankLocus 𝕜 n m).Nonempty :=
      ⟨WithNorm.ofX N 0, 0, by simp [rankLocus, Matrix.rank_zero], rfl⟩
    rw [Metric.le_infDist hne]
    rintro _ ⟨Z, hZ, rfl⟩
    rw [WithNorm.dist_eq N]
    have hZ_pos : posIndex Z ≤ m := by
      simp only [rankLocus, Set.mem_ofPred_eq, ← posIndex_add_negIndex_eq_rank] at hZ; omega
    have hconst : ∀ k : Fin n, eigDesc Y0 k = c0 := fun k =>
      eigDesc_diag_of_antitone (fun _ _ _ => le_rfl) k
    have hge_pow : 1 - (m : ℝ) / (n : ℝ) ≤ (N (Y0 - Z)) ^ t := by
      rw [schattenNorm_rpow]
      let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 + m < n)
      have hScard : S.card = n - m := by
        conv_rhs => rw [← Finset.card_fin (n - m)]
        refine Finset.card_bij (fun (i : Fin n) hi => (⟨i.1, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩ : Fin (n - m)))
          ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro b _
          refine ⟨⟨b.1, by omega⟩, ?_, by ext; rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      calc 1 - (m : ℝ) / (n : ℝ)
          = ((n - m : ℕ) : ℝ) * c0 ^ t := by
            rw [Real.inv_rpow (Real.rpow_nonneg hn_pos.le _),
              ← Real.rpow_mul hn_pos.le, one_div_mul_cancel htpos.ne', Real.rpow_one,
              Nat.cast_sub hmn, sub_mul, mul_inv_cancel₀ hn_pos.ne', div_eq_mul_inv]
        _ = ∑ _i ∈ S, c0 ^ t := by rw [Finset.sum_const, hScard, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, |eigDesc (Y0 - Z) i| ^ t := by
            refine Finset.sum_le_sum fun i hi => ?_
            have him : i.1 + m < n := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
            have hw := weyl_sub_of_posIndex_le (Y := Y0) (Z := Z) hZ_pos (i := i.1) him
            rw [hconst] at hw
            exact Real.rpow_le_rpow hc0_pos.le (hw.trans (le_abs_self _)) (by linarith)
        _ ≤ ∑ i : Fin n, |eigDesc (Y0 - Z) i| ^ t :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    calc (1 - (m : ℝ) / (n : ℝ)) ^ (1 / t)
        ≤ ((N (Y0 - Z)) ^ t) ^ (1 / t) := Real.rpow_le_rpow hval_nn hge_pow (by positivity)
      _ = N (Y0 - Z) := by
          rw [← Real.rpow_mul (N.nonneg _), mul_one_div_cancel htpos.ne', Real.rpow_one]
  have hbdd : BddAbove ((fun x => Metric.infDist x
      (globalClosure (fun p : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m p))) ''
      Metric.sphere (0 : WithNorm N) 1) :=
    ⟨(1 - (m : ℝ) / (n : ℝ)) ^ (1 / t), by rintro _ ⟨x, hx, rfl⟩; exact hupper x hx⟩
  have hW_eq : WithNorm.W_inf_norm N (sigFamily 𝕜 n m) = (1 - (m : ℝ) / (n : ℝ)) ^ (1 / t) := by
    unfold WithNorm.W_inf_norm W_inf
    apply le_antisymm
    · refine csSup_le (Set.Nonempty.image _ ⟨_, hY0_mem⟩) ?_
      rintro _ ⟨x, hx, rfl⟩; exact hupper x hx
    · exact hlower.trans (le_csSup hbdd ⟨WithNorm.ofX N Y0, hY0_mem, rfl⟩)
  rw [hW_eq, ← Real.rpow_mul hval_nn, one_div_mul_cancel htpos.ne', Real.rpow_one]

/-- **Section 2, Exact `W_1` in Schatten `t`-norm**:
For `1 ≤ m ≤ n` and `1 ≤ t < ∞`, `(W_1)^t = 1 - ⌊m / 2⌋ / n` on the Schatten `t`-norm unit sphere. -/
theorem schatten_W_one_rpow (t : ℝ) (ht : 1 ≤ t) (hn : 0 < n) (hmn : m ≤ n) :
    (WithNorm.W_norm (schattenNorm 𝕜 n t ht) (sigFamily 𝕜 n m) 1) ^ t =
      1 - ((m / 2 : ℕ) : ℝ) / (n : ℝ) := by
  let N := schattenNorm 𝕜 n t ht
  have htpos : 0 < t := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hval_nn : 0 ≤ 1 - ((m / 2 : ℕ) : ℝ) / (n : ℝ) := by
    have : ((m / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.div_le_self m 2).trans hmn
    rw [sub_nonneg, div_le_one hn_pos]; exact this
  let c0 : ℝ := ((n : ℝ) ^ (1 / t))⁻¹
  have hc0_pos : 0 < c0 := inv_pos.mpr (Real.rpow_pos_of_pos hn_pos _)
  let Ypos : HermMat 𝕜 n := HermMat.diag (fun _ => c0)
  let Yneg : HermMat 𝕜 n := -Ypos
  have hYpos_norm : N Ypos = 1 := by
    have hpow : (N Ypos) ^ t = 1 := by
      rw [schattenNorm_rpow]
      have hconst : ∀ k : Fin n, eigDesc Ypos k = c0 := fun k =>
        eigDesc_diag_of_antitone (fun _ _ _ => le_rfl) k
      simp_rw [hconst, abs_of_pos hc0_pos]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Real.inv_rpow (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le, one_div_mul_cancel htpos.ne', Real.rpow_one,
        mul_inv_cancel₀ hn_pos.ne']
    calc N Ypos = ((N Ypos) ^ t) ^ (1 / t) := by
          rw [← Real.rpow_mul (N.nonneg _), mul_one_div_cancel htpos.ne', Real.rpow_one]
      _ = 1 := by rw [hpow, Real.one_rpow]
  have hYneg_norm : N Yneg = 1 := by
    have h : N (-Ypos) = N Ypos := by simpa using N.map_smul' (-1) Ypos
    rw [show Yneg = -Ypos from rfl, h, hYpos_norm]
  have hYpos_mem : WithNorm.ofX N Ypos ∈ Metric.sphere (0 : WithNorm N) 1 :=
    (mem_sphere_ofX_iff N Ypos).mpr hYpos_norm
  have hYneg_mem : WithNorm.ofX N Yneg ∈ Metric.sphere (0 : WithNorm N) 1 :=
    (mem_sphere_ofX_iff N Yneg).mpr hYneg_norm
  have hclosed_B : ∀ p : Fin (m + 1),
      closedAttainable (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q) p =
        WithNorm.ofX N '' sigLocus 𝕜 n m p.1 := fun p =>
    (isClosed_image_ofX_herm N (isClosed_sigLocus m p.1)).closure_eq
  have hsingle_upper : ∀ (p : Fin (m + 1)) (x : WithNorm N), x ∈ Metric.sphere (0 : WithNorm N) 1 →
      strategyErr (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q) p x ≤
        (1 - ((min p.1 (m - p.1) : ℕ) : ℝ) / (n : ℝ)) ^ (1 / t) := by
    intro p x hx
    unfold strategyErr
    rw [hclosed_B p]
    let Y : HermMat 𝕜 n := WithNorm.toX N x
    have hY_norm : N Y = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right, WithNorm.norm_eq] using hx
    have hY_rpow : ∑ k : Fin n, |eigDesc Y k| ^ t = 1 := by
      rw [← schattenNorm_rpow t ht Y, hY_norm, Real.one_rpow]
    let k : ℕ := min p.1 (m - p.1)
    have hkn : k ≤ n := (min_le_left _ _).trans ((Nat.lt_succ_iff.mp p.2).trans hmn)
    obtain ⟨S, hScard, hSsum⟩ := exists_subset_card_sum_ge
      (f := fun j : Fin n => |eigDesc Y j| ^ t) (fun _ => Real.rpow_nonneg (abs_nonneg _) _) hkn
    rw [hY_rpow, mul_one] at hSsum
    have hSge : (k : ℝ) / (n : ℝ) ≤ ∑ j ∈ S, |eigDesc Y j| ^ t := by
      rw [div_le_iff₀ hn_pos]; linarith
    have hp_le : p.1 ≤ m := Nat.lt_succ_iff.mp p.2
    have hSpos : (S.filter (fun j => 0 < eigDesc Y j)).card ≤ p.1 :=
      (Finset.card_filter_le _ _).trans (hScard.le.trans (min_le_left _ _))
    have hSneg : (S.filter (fun j => eigDesc Y j < 0)).card ≤ m - p.1 :=
      (Finset.card_filter_le _ _).trans (hScard.le.trans (min_le_right _ _))
    have hrpow_le := schatten_infDist_sigLocus_rpow_le_compl t ht hp_le hmn Y S hSpos hSneg
    rw [hY_norm, Real.one_rpow] at hrpow_le
    calc Metric.infDist (WithNorm.ofX N Y) (WithNorm.ofX N '' sigLocus 𝕜 n m p.1)
        = ((Metric.infDist (WithNorm.ofX N Y) (WithNorm.ofX N '' sigLocus 𝕜 n m p.1)) ^ t) ^ (1 / t) := by
          rw [← Real.rpow_mul Metric.infDist_nonneg, mul_one_div_cancel htpos.ne', Real.rpow_one]
      _ ≤ (1 - (k : ℝ) / (n : ℝ)) ^ (1 / t) :=
          Real.rpow_le_rpow (Real.rpow_nonneg Metric.infDist_nonneg _) (by linarith) (by positivity)
  have hsingle_lower : ∀ (p : Fin (m + 1)),
      (1 - ((min p.1 (m - p.1) : ℕ) : ℝ) / (n : ℝ)) ^ (1 / t) ≤
        menuErr (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q)
          (Metric.sphere (0 : WithNorm N) 1) {p} (Finset.singleton_nonempty p) := by
    intro p
    have hp_le : p.1 ≤ m := Nat.lt_succ_iff.mp p.2
    have hbdd : BddAbove (menuPointErr (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q)
        {p} (Finset.singleton_nonempty p) '' Metric.sphere (0 : WithNorm N) 1) := by
      refine ⟨(1 - ((min p.1 (m - p.1) : ℕ) : ℝ) / (n : ℝ)) ^ (1 / t), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      simpa [menuPointErr] using hsingle_upper p x hx
    by_cases hside : p.1 ≤ m - p.1
    · have hmin : min p.1 (m - p.1) = p.1 := min_eq_left hside
      rw [hmin]
      have hval : (strategyErr (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q)
          p (WithNorm.ofX N Ypos)) ^ t = 1 - (p.1 : ℝ) / (n : ℝ) := by
        unfold strategyErr
        rw [hclosed_B p, schatten_infDist_sigLocus_rpow t ht hp_le hmn Ypos]
        have hconst : ∀ k : Fin n, eigDesc Ypos k = c0 := fun k =>
          eigDesc_diag_of_antitone (fun _ _ _ => le_rfl) k
        have hneg0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => m - p.1 ≤ n - 1 - k.1),
            (max (-eigDesc Ypos k) 0) ^ t = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hconst k, max_eq_right (by linarith), Real.zero_rpow htpos.ne']
        rw [hneg0, add_zero]
        have hcard : (Finset.univ.filter (fun k : Fin n => p.1 ≤ k.1)).card = n - p.1 := by
          by_cases hplt : p.1 < n
          · have : Finset.univ.filter (fun k : Fin n => p.1 ≤ k.1) = Finset.Ici ⟨p.1, hplt⟩ := by
              ext k; simp [Fin.le_def]
            rw [this, Fin.card_Ici]
          · have : Finset.univ.filter (fun k : Fin n => p.1 ≤ k.1) = ∅ := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]; omega
            rw [this, Finset.card_empty]; omega
        calc ∑ k ∈ Finset.univ.filter (fun k : Fin n => p.1 ≤ k.1), (max (eigDesc Ypos k) 0) ^ t
            = ∑ _k ∈ Finset.univ.filter (fun k : Fin n => p.1 ≤ k.1), c0 ^ t :=
              Finset.sum_congr rfl fun k _ => by rw [hconst k, max_eq_left hc0_pos.le]
          _ = ((n - p.1 : ℕ) : ℝ) * c0 ^ t := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ = 1 - (p.1 : ℝ) / (n : ℝ) := by
              rw [Real.inv_rpow (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
                one_div_mul_cancel htpos.ne', Real.rpow_one, Nat.cast_sub (hp_le.trans hmn),
                sub_mul, mul_inv_cancel₀ hn_pos.ne', div_eq_mul_inv]
      have hstr_eq : strategyErr (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q)
          p (WithNorm.ofX N Ypos) = (1 - (p.1 : ℝ) / (n : ℝ)) ^ (1 / t) := by
        have hnn : 0 ≤ strategyErr (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q)
            p (WithNorm.ofX N Ypos) := Metric.infDist_nonneg
        rw [← hval, ← Real.rpow_mul hnn, mul_one_div_cancel htpos.ne', Real.rpow_one]
      rw [← hstr_eq]
      exact le_csSup hbdd ⟨WithNorm.ofX N Ypos, hYpos_mem, by simp [menuPointErr]⟩
    · have hmin : min p.1 (m - p.1) = m - p.1 := min_eq_right (by omega)
      rw [hmin]
      have hval : (strategyErr (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q)
          p (WithNorm.ofX N Yneg)) ^ t = 1 - ((m - p.1 : ℕ) : ℝ) / (n : ℝ) := by
        unfold strategyErr
        rw [hclosed_B p, schatten_infDist_sigLocus_rpow t ht hp_le hmn Yneg]
        have hconst : ∀ k : Fin n, eigDesc Yneg k = -c0 := fun k => by
          rw [show Yneg = -Ypos from rfl, eigDesc_neg,
            eigDesc_diag_of_antitone (fun _ _ _ => le_rfl)]
        have hpos0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => p.1 ≤ k.1),
            (max (eigDesc Yneg k) 0) ^ t = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hconst k, max_eq_right (by linarith), Real.zero_rpow htpos.ne']
        rw [hpos0, zero_add]
        have hcard : (Finset.univ.filter (fun k : Fin n => m - p.1 ≤ n - 1 - k.1)).card = n - (m - p.1) := by
          by_cases hqlt : m - p.1 < n
          · have : Finset.univ.filter (fun k : Fin n => m - p.1 ≤ n - 1 - k.1) =
                Finset.Iic ⟨n - 1 - (m - p.1), by omega⟩ := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
                Fin.le_def]; omega
            rw [this, Fin.card_Iic]; dsimp; omega
          · have : Finset.univ.filter (fun k : Fin n => m - p.1 ≤ n - 1 - k.1) = ∅ := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]; omega
            rw [this, Finset.card_empty]; omega
        calc ∑ k ∈ Finset.univ.filter (fun k : Fin n => m - p.1 ≤ n - 1 - k.1),
              (max (-eigDesc Yneg k) 0) ^ t
            = ∑ _k ∈ Finset.univ.filter (fun k : Fin n => m - p.1 ≤ n - 1 - k.1), c0 ^ t :=
              Finset.sum_congr rfl fun k _ => by rw [hconst k, neg_neg, max_eq_left hc0_pos.le]
          _ = ((n - (m - p.1) : ℕ) : ℝ) * c0 ^ t := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ = 1 - ((m - p.1 : ℕ) : ℝ) / (n : ℝ) := by
              rw [Real.inv_rpow (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
                one_div_mul_cancel htpos.ne', Real.rpow_one,
                Nat.cast_sub ((Nat.sub_le m p.1).trans hmn),
                sub_mul, mul_inv_cancel₀ hn_pos.ne', div_eq_mul_inv]
      have hstr_eq : strategyErr (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q)
          p (WithNorm.ofX N Yneg) = (1 - ((m - p.1 : ℕ) : ℝ) / (n : ℝ)) ^ (1 / t) := by
        have hnn : 0 ≤ strategyErr (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q)
            p (WithNorm.ofX N Yneg) := Metric.infDist_nonneg
        rw [← hval, ← Real.rpow_mul hnn, mul_one_div_cancel htpos.ne', Real.rpow_one]
      rw [← hstr_eq]
      exact le_csSup hbdd ⟨WithNorm.ofX N Yneg, hYneg_mem, by simp [menuPointErr]⟩
  let p0 : Fin (m + 1) := ⟨m / 2, by omega⟩
  have hp0_min : min p0.1 (m - p0.1) = m / 2 := by dsimp [p0]; omega
  have hbdd_below : BddBelow { r : ℝ | ∃ (T : Finset (Fin (m + 1))) (hT : T.Nonempty), T.card ≤ 1 ∧
      r = menuErr (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q)
        (Metric.sphere (0 : WithNorm N) 1) T hT } := by
    refine ⟨0, ?_⟩
    rintro _ ⟨T, hT', -, rfl⟩
    unfold menuErr
    have ⟨q, hq⟩ := hT'
    have hbdd_T : BddAbove (menuPointErr (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q)
        T hT' '' Metric.sphere (0 : WithNorm N) 1) := by
      refine ⟨(1 - ((min q.1 (m - q.1) : ℕ) : ℝ) / (n : ℝ)) ^ (1 / t), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (Finset.inf'_le _ hq).trans (hsingle_upper q x hx)
    refine le_trans ?_ (le_csSup hbdd_T ⟨WithNorm.ofX N Ypos, hYpos_mem, rfl⟩)
    exact Finset.le_inf' hT' _ fun r _ => Metric.infDist_nonneg
  have hW1_eq : WithNorm.W_norm N (sigFamily 𝕜 n m) 1 =
      (1 - ((m / 2 : ℕ) : ℝ) / (n : ℝ)) ^ (1 / t) := by
    unfold WithNorm.W_norm W
    apply le_antisymm
    · refine (csInf_le hbdd_below ⟨{p0}, Finset.singleton_nonempty p0, by simp, rfl⟩).trans ?_
      refine csSup_le (Set.Nonempty.image _ ⟨_, hYpos_mem⟩) ?_
      rintro _ ⟨x, hx, rfl⟩
      simpa [menuPointErr, hp0_min] using hsingle_upper p0 x hx
    · refine le_csInf ⟨_, ⟨{p0}, Finset.singleton_nonempty p0, by simp, rfl⟩⟩ ?_
      rintro _ ⟨T, hT, hcard, rfl⟩
      have hcard1 : T.card = 1 := le_antisymm hcard (Finset.card_pos.mpr hT)
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hmin_le : min p.1 (m - p.1) ≤ m / 2 := by omega
      have hle_val : (1 - ((m / 2 : ℕ) : ℝ) / (n : ℝ)) ^ (1 / t) ≤
          (1 - ((min p.1 (m - p.1) : ℕ) : ℝ) / (n : ℝ)) ^ (1 / t) := by
        refine Real.rpow_le_rpow hval_nn ?_ (by positivity)
        have : ((min p.1 (m - p.1) : ℕ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hmin_le
        have hdiv : ((min p.1 (m - p.1) : ℕ) : ℝ) / (n : ℝ) ≤ ((m / 2 : ℕ) : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right this hn_pos.le
        linarith
      exact hle_val.trans (hsingle_lower p)
  rw [hW1_eq, ← Real.rpow_mul hval_nn, one_div_mul_cancel htpos.ne', Real.rpow_one]

/-- At `m = 1` in the effective model, both `W_inf^t` and `W_1^t` equal `1 - 1 / n`. -/
theorem schatten_m_eq_one_rpow (t : ℝ) (ht : 1 ≤ t) (hn : 1 ≤ n) :
    (WithNorm.W_inf_norm (schattenNorm 𝕜 n t ht) (fun _ : Unit => rankLocus 𝕜 n 1)) ^ t =
      1 - 1 / (n : ℝ) ∧
    (WithNorm.W_norm (schattenNorm 𝕜 n t ht) (fun _ : Unit => rankLocus 𝕜 n 1) 1) ^ t =
      1 - 1 / (n : ℝ) := by
  let N := schattenNorm 𝕜 n t ht
  have hglob1 : globalClosure (fun _ : Unit => WithNorm.ofX N '' rankLocus 𝕜 n 1) =
      WithNorm.ofX N '' rankLocus 𝕜 n 1 := by
    unfold globalClosure
    simp only [Set.iUnion_const]
    exact (isClosed_image_ofX_herm N (isClosed_rankLocus 1)).closure_eq
  have hInf : WithNorm.W_inf_norm N (fun _ : Unit => rankLocus 𝕜 n 1) =
      WithNorm.W_inf_norm N (sigFamily 𝕜 n 1) := by
    unfold WithNorm.W_inf_norm W_inf
    rw [hglob1, globalClosure_sigFamily_norm]
  have h1eq : WithNorm.W_norm N (fun _ : Unit => rankLocus 𝕜 n 1) 1 =
      WithNorm.W_inf_norm N (fun _ : Unit => rankLocus 𝕜 n 1) := by
    unfold WithNorm.W_norm WithNorm.W_inf_norm W W_inf
    have hcl1 : closedAttainable (fun _ : Unit => WithNorm.ofX N '' rankLocus 𝕜 n 1) () =
        WithNorm.ofX N '' rankLocus 𝕜 n 1 :=
      (isClosed_image_ofX_herm N (isClosed_rankLocus 1)).closure_eq
    have hset : { r : ℝ | ∃ (T : Finset Unit) (hT : T.Nonempty), T.card ≤ 1 ∧
        r = menuErr (fun _ : Unit => WithNorm.ofX N '' rankLocus 𝕜 n 1)
          (Metric.sphere (0 : WithNorm N) 1) T hT } =
        { sSup ((fun x => Metric.infDist x
          (globalClosure (fun _ : Unit => WithNorm.ofX N '' rankLocus 𝕜 n 1))) ''
          Metric.sphere (0 : WithNorm N) 1) } := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨T, hT, -, rfl⟩
        have hTunit : T = {()} := by
          ext u; cases u
          obtain ⟨v, hv⟩ := hT; cases v; simp [hv]
        subst hTunit
        unfold menuErr menuPointErr strategyErr
        simp only [Finset.inf'_singleton, hcl1, hglob1]
      · rintro rfl
        refine ⟨{()}, Finset.singleton_nonempty (), by simp, ?_⟩
        unfold menuErr menuPointErr strategyErr
        simp only [Finset.inf'_singleton, hcl1, hglob1]
    rw [hset, csInf_singleton]
  have hval := schatten_W_inf_rpow (𝕜 := 𝕜) (n := n) (m := 1) t ht (by omega) hn
  rw [Nat.cast_one] at hval
  exact ⟨by rw [hInf]; exact hval, by rw [h1eq, hInf]; exact hval⟩

/-- For `m > n`, the single connected component has full closed output `Set.univ`, so both
`W_inf = 0` and `W_1 = 0`. -/
theorem schatten_m_gt_n (N : RealNorm (HermMat 𝕜 n)) (hn : 0 < n) :
    WithNorm.W_inf_norm N (fun _ : Unit => (Set.univ : Set (HermMat 𝕜 n))) = 0 ∧
    WithNorm.W_norm N (fun _ : Unit => (Set.univ : Set (HermMat 𝕜 n))) 1 = 0 := by
  have hne : (Metric.sphere (0 : WithNorm N) 1).Nonempty := by
    let Y : HermMat 𝕜 n := HermMat.diag (fun _ => 1)
    have hY0 : Y ≠ 0 := by
      intro h0
      have := congrArg (fun M : HermMat 𝕜 n => M.1 ⟨0, hn⟩ ⟨0, hn⟩) h0
      simp [Y] at this
    have hNY : 0 < N Y := N.pos_of_ne_zero hY0
    refine ⟨WithNorm.ofX N ((N Y)⁻¹ • Y), (mem_sphere_ofX_iff N _).mpr ?_⟩
    rw [N.map_smul', abs_of_pos (inv_pos.mpr hNY), inv_mul_cancel₀ hNY.ne']
  have huniv_img : WithNorm.ofX N '' (Set.univ : Set (HermMat 𝕜 n)) = Set.univ := by
    ext y; exact ⟨fun _ => trivial, fun _ => ⟨WithNorm.toX N y, trivial, rfl⟩⟩
  have hglob : globalClosure (fun _ : Unit => WithNorm.ofX N '' (Set.univ : Set (HermMat 𝕜 n))) =
      Set.univ := by
    unfold globalClosure; simp [huniv_img, Set.iUnion_const]
  have hinf0 : ∀ x : WithNorm N, Metric.infDist x Set.univ = 0 :=
    fun x => Metric.infDist_zero_of_mem (Set.mem_univ x)
  have hWinf : WithNorm.W_inf_norm N (fun _ : Unit => (Set.univ : Set (HermMat 𝕜 n))) = 0 := by
    unfold WithNorm.W_inf_norm W_inf
    rw [hglob]
    have himg : (fun x : WithNorm N => Metric.infDist x Set.univ) '' Metric.sphere (0 : WithNorm N) 1 = {0} := by
      ext r; simp only [Set.mem_image, hinf0, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun h => by obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, h.symm⟩⟩
    rw [himg, csSup_singleton]
  have hW1 : WithNorm.W_norm N (fun _ : Unit => (Set.univ : Set (HermMat 𝕜 n))) 1 = 0 := by
    unfold WithNorm.W_norm W
    have hcl : closure (WithNorm.ofX N '' (Set.univ : Set (HermMat 𝕜 n))) = Set.univ := by
      rw [huniv_img, closure_univ]
    have hset : { r : ℝ | ∃ (T : Finset Unit) (hT : T.Nonempty), T.card ≤ 1 ∧
        r = menuErr (fun _ : Unit => WithNorm.ofX N '' (Set.univ : Set (HermMat 𝕜 n)))
          (Metric.sphere (0 : WithNorm N) 1) T hT } = {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨T, hT, -, rfl⟩
        unfold menuErr menuPointErr strategyErr closedAttainable
        have himg : (fun x : WithNorm N => T.inf' hT fun _ => Metric.infDist x
            (closure (WithNorm.ofX N '' Set.univ))) '' Metric.sphere (0 : WithNorm N) 1 = {0} := by
          ext s
          simp only [Set.mem_image, Set.mem_singleton_iff, hcl, hinf0, Finset.inf'_const]
          exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun h => by obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, h.symm⟩⟩
        rw [himg, csSup_singleton]
      · rintro rfl
        refine ⟨{()}, Finset.singleton_nonempty (), by simp, ?_⟩
        unfold menuErr menuPointErr strategyErr closedAttainable
        have himg : (fun x : WithNorm N => ({()} : Finset Unit).inf' (Finset.singleton_nonempty ())
            fun _ => Metric.infDist x (closure (WithNorm.ofX N '' Set.univ))) ''
            Metric.sphere (0 : WithNorm N) 1 = {0} := by
          ext s
          simp only [Set.mem_image, Set.mem_singleton_iff, hcl, hinf0, Finset.inf'_const]
          exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun h => by obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, h.symm⟩⟩
        rw [himg, csSup_singleton]
    rw [hset, csInf_singleton]
  exact ⟨hWinf, hW1⟩

/-! ### Operator norm (`t = ∞`) exact results (§2 of `SYMMETRIC.md`) -/

/-- For `m < n`, the operator norm already makes both `W_inf = 1` and `W_1 = 1`
(witnessed by the identity matrix `I_n`). -/
theorem opNorm_m_lt_n (hmn : m < n) :
    WithNorm.W_inf_norm (opNormHerm 𝕜 n) (sigFamily 𝕜 n m) = 1 ∧
    WithNorm.W_norm (opNormHerm 𝕜 n) (sigFamily 𝕜 n m) 1 = 1 := by
  let N := opNormHerm 𝕜 n
  have hn : 0 < n := by omega
  let I_n : HermMat 𝕜 n := HermMat.diag (fun _ => 1)
  have hI_eig : ∀ k : Fin n, eigDesc I_n k = 1 := fun k =>
    eigDesc_diag_of_antitone (fun _ _ _ => le_rfl) k
  have hI_norm : N I_n = 1 := by
    change (if h : 0 < n then max |eigDesc I_n ⟨0, h⟩| |eigDesc I_n ⟨n - 1, by omega⟩| else 0) = 1
    simp [hn, hI_eig]
  have hI_mem : WithNorm.ofX N I_n ∈ Metric.sphere (0 : WithNorm N) 1 :=
    (mem_sphere_ofX_iff N I_n).mpr hI_norm
  have hupper_p : ∀ (p : Fin (m + 1)) (x : WithNorm N), x ∈ Metric.sphere (0 : WithNorm N) 1 →
      strategyErr (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q) p x ≤ 1 := by
    intro p x hx
    unfold strategyErr closedAttainable
    have h0 : (0 : WithNorm N) ∈ closure (WithNorm.ofX N '' sigFamily 𝕜 n m p) :=
      subset_closure ⟨0, by simp [sigFamily, sigLocus, posIndex, negIndex, eigDesc_zero], rfl⟩
    calc Metric.infDist x (closure (WithNorm.ofX N '' sigFamily 𝕜 n m p))
        ≤ dist x 0 := Metric.infDist_le_dist_of_mem h0
      _ = 1 := by simpa [Metric.mem_sphere] using hx
  have hlower_I : ∀ Z ∈ rankLocus 𝕜 n m, 1 ≤ N (I_n - Z) := by
    intro Z hZ
    have hp_le : posIndex Z ≤ m := by
      simp only [rankLocus, Set.mem_ofPred_eq, ← posIndex_add_negIndex_eq_rank] at hZ; omega
    have hw := weyl_sub_of_posIndex_le (Y := I_n) (Z := Z) hp_le (i := 0) (by simpa using hmn)
    rw [hI_eig] at hw
    exact hw.trans ((le_abs_self _).trans (abs_eigDesc_le_opNormHerm (I_n - Z) ⟨0, hn⟩))
  have hWinf : WithNorm.W_inf_norm N (sigFamily 𝕜 n m) = 1 := by
    unfold WithNorm.W_inf_norm W_inf
    rw [globalClosure_sigFamily_norm]
    have hupper : ∀ x ∈ Metric.sphere (0 : WithNorm N) 1,
        Metric.infDist x (WithNorm.ofX N '' rankLocus 𝕜 n m) ≤ 1 := fun x hx => by
      have h0 : (0 : WithNorm N) ∈ WithNorm.ofX N '' rankLocus 𝕜 n m :=
        ⟨0, by simp [rankLocus, Matrix.rank_zero], rfl⟩
      calc Metric.infDist x (WithNorm.ofX N '' rankLocus 𝕜 n m)
          ≤ dist x 0 := Metric.infDist_le_dist_of_mem h0
        _ = 1 := by simpa [Metric.mem_sphere] using hx
    have hne_rk : (WithNorm.ofX N '' rankLocus 𝕜 n m).Nonempty :=
      ⟨WithNorm.ofX N 0, 0, by simp [rankLocus, Matrix.rank_zero], rfl⟩
    have h1_le : 1 ≤ Metric.infDist (WithNorm.ofX N I_n) (WithNorm.ofX N '' rankLocus 𝕜 n m) := by
      rw [Metric.le_infDist hne_rk]
      rintro _ ⟨Z, hZ, rfl⟩
      rw [WithNorm.dist_eq N]
      exact hlower_I Z hZ
    apply le_antisymm
    · refine csSup_le (Set.Nonempty.image _ ⟨_, hI_mem⟩) ?_
      rintro _ ⟨x, hx, rfl⟩; exact hupper x hx
    · exact h1_le.trans (le_csSup ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact hupper x hx⟩
        ⟨WithNorm.ofX N I_n, hI_mem, rfl⟩)
  have hW1 : WithNorm.W_norm N (sigFamily 𝕜 n m) 1 = 1 := by
    unfold WithNorm.W_norm W
    have hge : ∀ (T : Finset (Fin (m + 1))) (hT : T.Nonempty),
        1 ≤ menuErr (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q)
          (Metric.sphere (0 : WithNorm N) 1) T hT := by
      intro T hT
      have hbdd : BddAbove (menuPointErr (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q)
          T hT '' Metric.sphere (0 : WithNorm N) 1) := by
        obtain ⟨q, hq⟩ := hT
        refine ⟨1, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact (Finset.inf'_le _ hq).trans (hupper_p q x hx)
      refine le_trans ?_ (le_csSup hbdd ⟨WithNorm.ofX N I_n, hI_mem, rfl⟩)
      refine Finset.le_inf' hT _ fun q _ => ?_
      unfold strategyErr closedAttainable sigFamily
      have hcl : closure (WithNorm.ofX N '' sigLocus 𝕜 n m q.1) = WithNorm.ofX N '' sigLocus 𝕜 n m q.1 :=
        (isClosed_image_ofX_herm N (isClosed_sigLocus m q.1)).closure_eq
      have hne_q : (WithNorm.ofX N '' sigLocus 𝕜 n m q.1).Nonempty :=
        ⟨WithNorm.ofX N 0, 0, by simp [sigLocus, posIndex, negIndex, eigDesc_zero], rfl⟩
      rw [hcl, Metric.le_infDist hne_q]
      rintro _ ⟨Z, hZ, rfl⟩
      rw [WithNorm.dist_eq N]
      have hZ_rk : Z ∈ rankLocus 𝕜 n m := by
        simp only [sigLocus, rankLocus, Set.mem_ofPred_eq, ← posIndex_add_negIndex_eq_rank] at hZ ⊢
        have := q.2; omega
      exact hlower_I Z hZ_rk
    let p0 : Fin (m + 1) := ⟨0, by omega⟩
    have hbdd_below : BddBelow { r : ℝ | ∃ (T : Finset (Fin (m + 1))) (hT : T.Nonempty), T.card ≤ 1 ∧
        r = menuErr (fun q : Fin (m + 1) => WithNorm.ofX N '' sigFamily 𝕜 n m q)
          (Metric.sphere (0 : WithNorm N) 1) T hT } :=
      ⟨1, by rintro _ ⟨T, hT, -, rfl⟩; exact hge T hT⟩
    apply le_antisymm
    · refine (csInf_le hbdd_below ⟨{p0}, Finset.singleton_nonempty p0, by simp, rfl⟩).trans ?_
      refine csSup_le (Set.Nonempty.image _ ⟨_, hI_mem⟩) ?_
      rintro _ ⟨x, hx, rfl⟩
      simpa [menuPointErr] using hupper_p p0 x hx
    · refine le_csInf ⟨_, ⟨{p0}, Finset.singleton_nonempty p0, by simp, rfl⟩⟩ ?_
      rintro _ ⟨T, hT, -, rfl⟩
      exact hge T hT
  exact ⟨hWinf, hW1⟩

/-- For `m = n`, the operator norm gives error `1` for EVERY menu `T` omitting a signature `p`
(witnessed by `diag(+1^p, -1^{n-p})`). -/
theorem opNorm_m_eq_n_omitting_signature (hn : 0 < n)
    (T : Finset (Fin (n + 1))) (hT : T.Nonempty) (p : Fin (n + 1)) (hp : p ∉ T) :
    menuErr (fun q : Fin (n + 1) => WithNorm.ofX (opNormHerm 𝕜 n) '' sigFamily 𝕜 n n q)
      (Metric.sphere (0 : WithNorm (opNormHerm 𝕜 n)) 1) T hT = 1 := by
  let N := opNormHerm 𝕜 n
  let d : Fin n → ℝ := fun k => if k.1 < p.1 then 1 else -1
  have hd_anti : Antitone d := fun a b hab => by
    dsimp [d]; split_ifs <;> linarith [show a.1 ≤ b.1 from hab]
  let Yp : HermMat 𝕜 n := HermMat.diag d
  have hYp_eig : ∀ k : Fin n, eigDesc Yp k = d k := fun k => eigDesc_diag_of_antitone hd_anti k
  have hYp_norm : N Yp = 1 := by
    change (if h : 0 < n then max |eigDesc Yp ⟨0, h⟩| |eigDesc Yp ⟨n - 1, by omega⟩| else 0) = 1
    simp only [hn, ↓reduceDIte, hYp_eig, d]
    split_ifs <;> norm_num
  have hYp_mem : WithNorm.ofX N Yp ∈ Metric.sphere (0 : WithNorm N) 1 :=
    (mem_sphere_ofX_iff N Yp).mpr hYp_norm
  have hupper_p : ∀ (q : Fin (n + 1)) (x : WithNorm N), x ∈ Metric.sphere (0 : WithNorm N) 1 →
      strategyErr (fun r : Fin (n + 1) => WithNorm.ofX N '' sigFamily 𝕜 n n r) q x ≤ 1 := by
    intro q x hx
    unfold strategyErr closedAttainable
    have h0 : (0 : WithNorm N) ∈ closure (WithNorm.ofX N '' sigFamily 𝕜 n n q) :=
      subset_closure ⟨0, by simp [sigFamily, sigLocus, posIndex, negIndex, eigDesc_zero], rfl⟩
    calc Metric.infDist x (closure (WithNorm.ofX N '' sigFamily 𝕜 n n q))
        ≤ dist x 0 := Metric.infDist_le_dist_of_mem h0
      _ = 1 := by simpa [Metric.mem_sphere] using hx
  have hbdd : BddAbove (menuPointErr (fun r : Fin (n + 1) => WithNorm.ofX N '' sigFamily 𝕜 n n r)
      T hT '' Metric.sphere (0 : WithNorm N) 1) := by
    obtain ⟨q, hq⟩ := hT
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (Finset.inf'_le _ hq).trans (hupper_p q x hx)
  apply le_antisymm
  · refine csSup_le (Set.Nonempty.image _ ⟨_, hYp_mem⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, hq⟩ := hT
    exact (Finset.inf'_le _ hq).trans (hupper_p q x hx)
  · refine le_trans ?_ (le_csSup hbdd ⟨WithNorm.ofX N Yp, hYp_mem, rfl⟩)
    refine Finset.le_inf' hT _ fun q hq => ?_
    have hqp : q.1 ≠ p.1 := fun h => hp (Fin.ext h ▸ hq)
    unfold strategyErr closedAttainable sigFamily
    have hcl : closure (WithNorm.ofX N '' sigLocus 𝕜 n n q.1) = WithNorm.ofX N '' sigLocus 𝕜 n n q.1 :=
      (isClosed_image_ofX_herm N (isClosed_sigLocus n q.1)).closure_eq
    have hne_q : (WithNorm.ofX N '' sigLocus 𝕜 n n q.1).Nonempty :=
      ⟨WithNorm.ofX N 0, 0, by simp [sigLocus, posIndex, negIndex, eigDesc_zero], rfl⟩
    rw [hcl, Metric.le_infDist hne_q]
    rintro _ ⟨Z, hZ, rfl⟩
    rw [WithNorm.dist_eq N]
    rcases lt_or_gt_of_ne hqp with hlt | hgt
    · have hq_lt_n : q.1 < n := by omega
      have hw := weyl_sub_of_posIndex_le (Y := Yp) (Z := Z) hZ.1 (i := 0) (by simpa using hq_lt_n)
      have hval : eigDesc Yp ⟨0 + q.1, by omega⟩ = 1 := by rw [hYp_eig]; simp [d, hlt]
      rw [hval] at hw
      exact hw.trans ((le_abs_self _).trans (abs_eigDesc_le_opNormHerm (Yp - Z) ⟨0, hn⟩))
    · have hnq_lt_n : n - q.1 < n := by omega
      have hZneg : posIndex (-Z) ≤ n - q.1 := by rw [posIndex_neg]; exact hZ.2
      have hw := weyl_sub_of_posIndex_le (Y := -Yp) (Z := -Z) hZneg (i := 0) (by simpa using hnq_lt_n)
      have hsub : -Yp - (-Z) = -(Yp - Z) := by abel
      rw [hsub, eigDesc_neg Yp, eigDesc_neg (Yp - Z)] at hw
      have hval : -eigDesc Yp ⟨n - 1 - (0 + (n - q.1)), by omega⟩ = 1 := by
        rw [hYp_eig]
        have hnotlt : ¬ (n - 1 - (n - q.1) < p.1) := by omega
        simp [d, hnotlt]
      rw [hval] at hw
      exact hw.trans ((neg_le_abs _).trans (abs_eigDesc_le_opNormHerm (Yp - Z) ⟨n - 1 - 0, by omega⟩))

/-- **Strict gap at `m = n` under EVERY `RealNorm` on `HermMat 𝕜 n`** (§2 of `SYMMETRIC.md`,
via INTRINSIC Theorem 3 / `NormRobustness.lean`):
For `n ≥ 2` and EVERY `RealNorm N` on `HermMat 𝕜 n`, `W_inf = 0 < W_1`. -/
theorem every_norm_strict_gap_m_eq_n (hn : 2 ≤ n) (N : RealNorm (HermMat 𝕜 n)) :
    WithNorm.W_inf_norm N (sigFamily 𝕜 n n) = 0 ∧
    0 < WithNorm.W_norm N (sigFamily 𝕜 n n) 1 := by
  have hn0 : 0 < n := by omega
  have hfull : rankLocus 𝕜 n n = Set.univ := by
    ext Y
    simp only [rankLocus, Set.mem_ofPred_eq, Set.mem_univ, iff_true,
      ← posIndex_add_negIndex_eq_rank]
    have hdisj : Disjoint
        (Finset.univ.filter (fun k : Fin n => 0 < eigDesc Y k))
        (Finset.univ.filter (fun k : Fin n => eigDesc Y k < 0)) := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; linarith
    calc posIndex Y + negIndex Y
        = ((Finset.univ.filter (fun k : Fin n => 0 < eigDesc Y k)) ∪
            (Finset.univ.filter (fun k : Fin n => eigDesc Y k < 0))).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Finset.card_fin n
  have hWinf : WithNorm.W_inf_norm N (sigFamily 𝕜 n n) = 0 := by
    have h1 := (schatten_m_gt_n N hn0).1
    unfold WithNorm.W_inf_norm W_inf at h1 ⊢
    rw [globalClosure_sigFamily_norm, hfull]
    have huniv_img : WithNorm.ofX N '' (Set.univ : Set (HermMat 𝕜 n)) = Set.univ := by
      ext y; exact ⟨fun _ => trivial, fun _ => ⟨WithNorm.toX N y, trivial, rfl⟩⟩
    have hglob : globalClosure (fun _ : Unit => WithNorm.ofX N '' (Set.univ : Set (HermMat 𝕜 n))) =
        WithNorm.ofX N '' Set.univ := by
      unfold globalClosure; simp [huniv_img, Set.iUnion_const]
    rwa [hglob] at h1
  obtain ⟨c, C, hc, hC, hequiv⟩ := RealNorm.equiv_ambient N
  obtain ⟨c_op, C_op, hc_op, hC_op, hequiv_op⟩ := RealNorm.equiv_ambient (opNormHerm 𝕜 n)
  have hW1_pos : 0 < WithNorm.W_norm N (sigFamily 𝕜 n n) 1 := by
    have hsingle : ∀ p : Fin (n + 1),
        (c * c_op) / (C * C_op) ≤ menuErr (fun r : Fin (n + 1) => WithNorm.ofX N '' sigFamily 𝕜 n n r)
          (Metric.sphere (0 : WithNorm N) 1) {p} (Finset.singleton_nonempty p) := by
      intro p
      let q : Fin (n + 1) := if p.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hqp : q ≠ p := by
        intro h; dsimp [q] at h
        split_ifs at h with hp0
        · have := congrArg Fin.val h; dsimp at this; omega
        · exact hp0 (congrArg Fin.val h).symm
      let d : Fin n → ℝ := fun k => if k.1 < q.1 then 1 else -1
      have hd_anti : Antitone d := fun a b hab => by
        dsimp [d]; split_ifs <;> linarith [show a.1 ≤ b.1 from hab]
      let Yq : HermMat 𝕜 n := HermMat.diag d
      have hYq_eig : ∀ k : Fin n, eigDesc Yq k = d k := fun k => eigDesc_diag_of_antitone hd_anti k
      have hYq_op : opNormHerm 𝕜 n Yq = 1 := by
        change (if h : 0 < n then max |eigDesc Yq ⟨0, h⟩| |eigDesc Yq ⟨n - 1, by omega⟩| else 0) = 1
        simp only [hn0, ↓reduceDIte, hYq_eig, d]; split_ifs <;> norm_num
      have hYq_ne : Yq ≠ 0 := fun h0 => by
        rw [h0, (opNormHerm 𝕜 n).map_zero] at hYq_op; norm_num at hYq_op
      have hNYq_pos : 0 < N Yq := N.pos_of_ne_zero hYq_ne
      let x : HermMat 𝕜 n := (N Yq)⁻¹ • Yq
      have hx_norm : N x = 1 := by
        rw [N.map_smul', abs_of_pos (inv_pos.mpr hNYq_pos), inv_mul_cancel₀ hNYq_pos.ne']
      have hx_mem : WithNorm.ofX N x ∈ Metric.sphere (0 : WithNorm N) 1 :=
        (mem_sphere_ofX_iff N x).mpr hx_norm
      have hbdd : BddAbove (menuPointErr (fun r : Fin (n + 1) => WithNorm.ofX N '' sigFamily 𝕜 n n r)
          {p} (Finset.singleton_nonempty p) '' Metric.sphere (0 : WithNorm N) 1) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        simp only [menuPointErr, Finset.inf'_singleton, strategyErr, closedAttainable]
        have h0 : (0 : WithNorm N) ∈ closure (WithNorm.ofX N '' sigFamily 𝕜 n n p) :=
          subset_closure ⟨0, by simp [sigFamily, sigLocus, posIndex, negIndex, eigDesc_zero], rfl⟩
        exact (Metric.infDist_le_dist_of_mem h0).trans_eq (by simpa [Metric.mem_sphere] using hy)
      refine le_trans ?_ (le_csSup hbdd ⟨WithNorm.ofX N x, hx_mem, rfl⟩)
      simp only [menuPointErr, Finset.inf'_singleton, strategyErr, closedAttainable, sigFamily]
      have hcl : closure (WithNorm.ofX N '' sigLocus 𝕜 n n p.1) = WithNorm.ofX N '' sigLocus 𝕜 n n p.1 :=
        (isClosed_image_ofX_herm N (isClosed_sigLocus n p.1)).closure_eq
      have hne_p : (WithNorm.ofX N '' sigLocus 𝕜 n n p.1).Nonempty :=
        ⟨WithNorm.ofX N 0, 0, by simp [sigLocus, posIndex, negIndex, eigDesc_zero], rfl⟩
      rw [hcl, Metric.le_infDist hne_p]
      rintro _ ⟨Z, hZ, rfl⟩
      rw [WithNorm.dist_eq N]
      let Z' : HermMat 𝕜 n := (N Yq) • Z
      have hZ'_mem : Z' ∈ sigLocus 𝕜 n n p.1 := by
        have hpos_eq : posIndex Z' = posIndex Z := by
          unfold posIndex; congr 1; ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z',
            eigDesc_smul_nonneg hNYq_pos.le]
          exact mul_pos_iff_of_pos_left hNYq_pos
        have hneg_eq : negIndex Z' = negIndex Z := by
          unfold negIndex; congr 1; ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z',
            eigDesc_smul_nonneg hNYq_pos.le]
          exact ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hNYq_pos h⟩
        exact ⟨hpos_eq ▸ hZ.1, hneg_eq ▸ hZ.2⟩
      have hop_ge : 1 ≤ opNormHerm 𝕜 n (Yq - Z') := by
        have hqp_val : p.1 ≠ q.1 := fun h => hqp (Fin.ext h.symm)
        rcases lt_or_gt_of_ne hqp_val with hlt | hgt
        · have hp_lt_n : p.1 < n := by omega
          have hw := weyl_sub_of_posIndex_le (Y := Yq) (Z := Z') hZ'_mem.1 (i := 0) (by simpa using hp_lt_n)
          have hval : eigDesc Yq ⟨0 + p.1, by omega⟩ = 1 := by rw [hYq_eig]; simp [d, hlt]
          rw [hval] at hw
          exact hw.trans ((le_abs_self _).trans (abs_eigDesc_le_opNormHerm (Yq - Z') ⟨0, hn0⟩))
        · have hnp_lt_n : n - p.1 < n := by omega
          have hZneg : posIndex (-Z') ≤ n - p.1 := by rw [posIndex_neg]; exact hZ'_mem.2
          have hw := weyl_sub_of_posIndex_le (Y := -Yq) (Z := -Z') hZneg (i := 0) (by simpa using hnp_lt_n)
          have hsub : -Yq - (-Z') = -(Yq - Z') := by abel
          rw [hsub, eigDesc_neg Yq, eigDesc_neg (Yq - Z')] at hw
          have hval : -eigDesc Yq ⟨n - 1 - (0 + (n - p.1)), by omega⟩ = 1 := by
            rw [hYq_eig]
            have hnotlt : ¬ (n - 1 - (n - p.1) < q.1) := by omega
            simp [d, hnotlt]
          rw [hval] at hw
          exact hw.trans ((neg_le_abs _).trans (abs_eigDesc_le_opNormHerm (Yq - Z') ⟨n - 1 - 0, by omega⟩))
      have hNYq_le : N Yq ≤ C / c_op := by
        have h1 : N Yq ≤ C * ‖Yq‖ := (hequiv Yq).2
        have h2 : c_op * ‖Yq‖ ≤ opNormHerm 𝕜 n Yq := (hequiv_op Yq).1
        rw [hYq_op] at h2
        have h3 : ‖Yq‖ ≤ 1 / c_op := by rw [le_div_iff₀ hc_op]; linarith
        calc N Yq ≤ C * (1 / c_op) := h1.trans (mul_le_mul_of_nonneg_left h3 hC.le)
          _ = C / c_op := by ring
      have hNdiff_ge : c / C_op ≤ N (Yq - Z') := by
        have h1 : c * ‖Yq - Z'‖ ≤ N (Yq - Z') := (hequiv (Yq - Z')).1
        have h2 : opNormHerm 𝕜 n (Yq - Z') ≤ C_op * ‖Yq - Z'‖ := (hequiv_op (Yq - Z')).2
        have h3 : 1 / C_op ≤ ‖Yq - Z'‖ := by rw [div_le_iff₀ hC_op]; linarith
        calc c / C_op = c * (1 / C_op) := by ring
          _ ≤ c * ‖Yq - Z'‖ := mul_le_mul_of_nonneg_left h3 hc.le
          _ ≤ N (Yq - Z') := h1
      have hscale : x - Z = (N Yq)⁻¹ • (Yq - Z') := by
        dsimp only [x, Z']
        rw [smul_sub, inv_smul_smul₀ hNYq_pos.ne']
      change _ ≤ N (x - Z)
      rw [hscale, N.map_smul', abs_of_pos (inv_pos.mpr hNYq_pos)]
      calc (c * c_op) / (C * C_op)
          = (C / c_op)⁻¹ * (c / C_op) := by field_simp
        _ ≤ (N Yq)⁻¹ * (c / C_op) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hNYq_pos hNYq_le) (div_nonneg hc.le hC_op.le)
        _ ≤ (N Yq)⁻¹ * N (Yq - Z') :=
            mul_le_mul_of_nonneg_left hNdiff_ge (inv_nonneg.mpr hNYq_pos.le)
    have hconst_pos : 0 < (c * c_op) / (C * C_op) := by positivity
    refine lt_of_lt_of_le hconst_pos ?_
    unfold WithNorm.W_norm W
    let p0 : Fin (n + 1) := ⟨0, by omega⟩
    refine le_csInf ⟨_, ⟨{p0}, Finset.singleton_nonempty p0, by simp, rfl⟩⟩ ?_
    rintro _ ⟨T, hT, hcard, rfl⟩
    have hcard1 : T.card = 1 := le_antisymm hcard (Finset.card_pos.mpr hT)
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard1
    exact hsingle p
  exact ⟨hWinf, hW1_pos⟩

end MenuErrorsSection2

end StructureCompetition
