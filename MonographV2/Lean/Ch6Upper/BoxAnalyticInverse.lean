module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Data.Matrix.Mul

/-!
# Quantitative Weighted & Unweighted Box Contraction and Real-Analytic Local Inverse

Shared analytical foundation for Chapter 6 upper-half interval/ball certificates
(Leaves B, D, E, G: `REAL-SPECTRA-67`, `SEVEN-42`, `EIGHT-55`, `CUBIC-LINE`).
Proves existence, box uniqueness, Fréchet derivative invertibility, and `AnalyticAt ℝ`
for preconditioned Newton contractions in arbitrary finite dimension `Fin n → ℝ`
under any weighted or unweighted sup-norm.
-/

@[expose] public section

namespace Ch6Upper.BoxInverse

open Metric Set
open scoped Matrix

noncomputable section

abbrev VecN (n : ℕ) := Fin n → ℝ

/-- Continuous linear map on `Fin n → ℝ` induced by an `n × n` real matrix. -/
def clmOfMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : VecN n →L[ℝ] VecN n :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

@[simp]
theorem clmOfMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : VecN n) (i : Fin n) :
    clmOfMatrix A v i = ∑ j : Fin n, A i j * v j := by
  change (A *ᵥ v) i = _
  rfl

/-- Diagonal scaling linear isomorphism `(diagEquiv wt u) i = wt i * u i` for positive weights. -/
def diagEquiv {n : ℕ} (wt : Fin n → ℝ) (hwt : ∀ i, 0 < wt i) : VecN n ≃L[ℝ] VecN n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u i => wt i * u i
      invFun := fun z i => z i / wt i
      map_add' := fun u v => by ext i; simp [mul_add]
      map_smul' := fun r u => by ext i; simp [mul_left_comm]
      left_inv := fun u => by
        ext i; dsimp; rw [mul_div_cancel_left₀ _ (ne_of_gt (hwt i))]
      right_inv := fun z => by
        ext i; dsimp; rw [mul_div_cancel₀ _ (ne_of_gt (hwt i))] }

@[simp]
theorem diagEquiv_apply {n : ℕ} (wt : Fin n → ℝ) (hwt : ∀ i, 0 < wt i) (u : VecN n) (i : Fin n) :
    diagEquiv wt hwt u i = wt i * u i := rfl

@[simp]
theorem diagEquiv_symm_apply {n : ℕ} (wt : Fin n → ℝ) (hwt : ∀ i, 0 < wt i) (z : VecN n) (i : Fin n) :
    (diagEquiv wt hwt).symm z i = z i / wt i := rfl

private lemma finset_sum_div {ι : Type*} (s : Finset ι) (g : ι → ℝ) (d : ℝ) :
    (∑ i ∈ s, g i) / d = ∑ i ∈ s, g i / d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_div, ih, Finset.sum_insert ha]

/-- Sup-norm operator bound on `Fin n → ℝ` from row `ℓ₁` bounds. -/
theorem opNorm_le_of_row_sum_le {n : ℕ} (L : VecN n →L[ℝ] VecN n) {M : ℝ} (hM : 0 ≤ M)
    (hrows : ∀ i : Fin n, ∑ j : Fin n, |(L (Pi.single j 1)) i| ≤ M) :
    ‖L‖ ≤ M := by
  refine L.opNorm_le_bound hM (fun v => ?_)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg v))]
  intro i
  have hv_decomp : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hLv : (L v) i = ∑ j : Fin n, v j * (L (Pi.single j 1)) i := by
    conv_lhs => rw [hv_decomp, map_sum]
    simp [Finset.sum_apply]
  rw [hLv]
  calc
    |∑ j : Fin n, v j * (L (Pi.single j 1)) i|
        ≤ ∑ j : Fin n, |v j * (L (Pi.single j 1)) i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |v j| * |(L (Pi.single j 1)) i| := by
        refine Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j : Fin n, ‖v‖ * |(L (Pi.single j 1)) i| := by
        refine Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (norm_le_pi_norm v j) (abs_nonneg _)
    _ = ‖v‖ * ∑ j : Fin n, |(L (Pi.single j 1)) i| := by rw [← Finset.mul_sum]
    _ ≤ M * ‖v‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hrows i) (norm_nonneg v)

theorem one_sub_defect_norm_le {n : ℕ} {P L : VecN n →L[ℝ] VecN n} {c : ℝ}
    (hdef : ‖ContinuousLinearMap.id ℝ (VecN n) - P.comp L‖ ≤ c) (v : VecN n) :
    (1 - c) * ‖v‖ ≤ ‖P (L v)‖ := by
  let E : VecN n →L[ℝ] VecN n := ContinuousLinearMap.id ℝ (VecN n) - P.comp L
  have hv : v = P (L v) + E v := by simp [E]
  have h1 : ‖v‖ ≤ ‖P (L v)‖ + ‖E v‖ := by
    conv_lhs => rw [hv]
    exact norm_add_le _ _
  have h2 : ‖E v‖ ≤ c * ‖v‖ :=
    (E.le_opNorm v).trans (mul_le_mul_of_nonneg_right hdef (norm_nonneg v))
  linarith

theorem linear_bijective_of_defect_lt_one {n : ℕ} {P L : VecN n →L[ℝ] VecN n} {c : ℝ}
    (hc : c < 1) (hdef : ‖ContinuousLinearMap.id ℝ (VecN n) - P.comp L‖ ≤ c) :
    Function.Bijective L := by
  have hinj : Function.Injective L.toLinearMap := by
    intro x y hxy
    have hsub : L (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    have hbd := one_sub_defect_norm_le hdef (x - y)
    rw [hsub, map_zero, norm_zero] at hbd
    have hpos : 0 < 1 - c := by linarith
    have hnorm0 : ‖x - y‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

def equivOfDefectLtOne {n : ℕ} (P L : VecN n →L[ℝ] VecN n) {c : ℝ}
    (hc : c < 1) (hdef : ‖ContinuousLinearMap.id ℝ (VecN n) - P.comp L‖ ≤ c) :
    VecN n ≃L[ℝ] VecN n :=
  (LinearEquiv.ofBijective L.toLinearMap (linear_bijective_of_defect_lt_one hc hdef)).toContinuousLinearEquiv

@[simp]
theorem equivOfDefectLtOne_toCLM {n : ℕ} (P L : VecN n →L[ℝ] VecN n) {c : ℝ}
    (hc : c < 1) (hdef : ‖ContinuousLinearMap.id ℝ (VecN n) - P.comp L‖ ≤ c) :
    (equivOfDefectLtOne P L hc hdef : VecN n →L[ℝ] VecN n) = L := by
  ext v; rfl

theorem preconditioner_injective_of_defect_lt_one {n : ℕ} {P L : VecN n →L[ℝ] VecN n} {c : ℝ}
    (hc : c < 1) (hdef : ‖ContinuousLinearMap.id ℝ (VecN n) - P.comp L‖ ≤ c) :
    Function.Injective P := by
  have hbij := linear_bijective_of_defect_lt_one hc hdef
  intro x y hxy
  have hsub : P (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
  rcases hbij.2 (x - y) with ⟨v, hv⟩
  have hbd := one_sub_defect_norm_le hdef v
  rw [hv, hsub, norm_zero] at hbd
  have hpos : 0 < 1 - c := by linarith
  have hv0 : v = 0 := norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))
  have hxy0 : x - y = 0 := by rw [← hv, hv0, map_zero]
  exact sub_eq_zero.mp hxy0

/-- Unweighted quantitative contraction and real-analytic local inverse on `Metric.closedBall 0 R`. -/
theorem unweighted_box_analytic_inverse {n : ℕ}
    (F : VecN n → VecN n) (P : VecN n →L[ℝ] VecN n)
    {R c η M ρOpen : ℝ}
    (hR : 0 < R) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (_hη : 0 ≤ η) (hM : 0 ≤ M) (_hρ : 0 < ρOpen)
    (hbudget : η + M * ρOpen < (1 - c) * R)
    (hAn : ∀ u : VecN n, ‖u‖ ≤ R → AnalyticAt ℝ F u)
    (hP : ‖P‖ ≤ M)
    (hRes : ‖P (F 0)‖ ≤ η)
    (hDef : ∀ u : VecN n, ‖u‖ ≤ R →
      ‖ContinuousLinearMap.id ℝ (VecN n) - P.comp (fderiv ℝ F u)‖ ≤ c) :
    ∃ ψ : VecN n → VecN n, ∀ w : VecN n, ‖w‖ < ρOpen →
      ‖ψ w‖ < R ∧
      F (ψ w) = w ∧
      (∀ u' : VecN n, ‖u'‖ ≤ R → F u' = w → u' = ψ w) ∧
      Function.Bijective (fderiv ℝ F (ψ w)) ∧
      AnalyticAt ℝ ψ w := by
  classical
  have hPinj : Function.Injective P :=
    preconditioner_injective_of_defect_lt_one hc1 (hDef 0 (by simp [hR.le]))
  have hex : ∀ {w : VecN n}, ‖w‖ < ρOpen →
      ∃ u : VecN n, (‖u‖ < R ∧ F u = w) ∧
        ∀ u' : VecN n, ‖u'‖ ≤ R → F u' = w → u' = u := by
    intro w hw
    let B : Set (VecN n) := Metric.closedBall 0 R
    let Tw : VecN n → VecN n := fun u => u - P (F u - w)
    have hTw_diff : ∀ u : VecN n, ‖u‖ ≤ R →
        HasFDerivAt Tw (ContinuousLinearMap.id ℝ (VecN n) - P.comp (fderiv ℝ F u)) u := by
      intro u hu
      have h1 : HasFDerivAt (fun v => F v - w) (fderiv ℝ F u) u := by
        simpa using (hAn u hu).differentiableAt.hasFDerivAt.sub (hasFDerivAt_const w u)
      have h2 : HasFDerivAt (fun v => P (F v - w)) (P.comp (fderiv ℝ F u)) u :=
        P.hasFDerivAt.comp u h1
      exact (hasFDerivAt_id u).sub h2
    have hLip : ∀ x ∈ B, ∀ y ∈ B, ‖Tw y - Tw x‖ ≤ c * ‖y - x‖ := by
      intro x hx y hy
      refine Convex.norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ)
        (fun u hu => (hTw_diff u (by simpa [B, Metric.mem_closedBall] using hu)).differentiableAt)
        (fun u hu => by
          have hu' : ‖u‖ ≤ R := by simpa [B, Metric.mem_closedBall] using hu
          rw [(hTw_diff u hu').fderiv]
          exact hDef u hu')
        (convex_closedBall 0 R) hx hy
    have hcenter_lt : ‖Tw 0‖ < (1 - c) * R := by
      have hsub : Tw 0 = -(P (F 0) - P w) := by dsimp [Tw]; rw [map_sub]; abel
      rw [hsub, norm_neg]
      have h1 : ‖P (F 0) - P w‖ ≤ ‖P (F 0)‖ + ‖P w‖ := norm_sub_le _ _
      have h2 : ‖P w‖ ≤ M * ‖w‖ := by
        calc ‖P w‖ ≤ ‖P‖ * ‖w‖ := P.le_opNorm w
          _ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg w)
      have h3 : M * ‖w‖ ≤ M * ρOpen := mul_le_mul_of_nonneg_left hw.le hM
      linarith
    have h0B : (0 : VecN n) ∈ B := Metric.mem_closedBall_self hR.le
    have hmaps_strict : ∀ u ∈ B, ‖Tw u‖ < R := by
      intro u hu
      have hu_le : ‖u‖ ≤ R := by simpa [B, Metric.mem_closedBall] using hu
      have hstep := hLip 0 h0B u hu
      rw [sub_zero] at hstep
      have htri : ‖Tw u‖ ≤ ‖Tw u - Tw 0‖ + ‖Tw 0‖ := by
        simpa using norm_add_le (Tw u - Tw 0) (Tw 0)
      have hcu : c * ‖u‖ ≤ c * R := mul_le_mul_of_nonneg_left hu_le hc0
      linarith
    have hmaps : Set.MapsTo Tw B B := by
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hmaps_strict u hu).le
    let K : NNReal := ⟨c, hc0⟩
    have hContract : ContractingWith K (hmaps.restrict Tw B B) := by
      refine ⟨hc1, ?_⟩
      rw [lipschitzWith_iff_dist_le_mul]
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      change ‖Tw x - Tw y‖ ≤ c * ‖x - y‖
      exact hLip y hy x hx
    obtain ⟨u, huB, hfix, -, -⟩ := ContractingWith.exists_fixedPoint'
      Metric.isClosed_closedBall.isComplete hmaps hContract h0B (edist_ne_top _ _)
    have hu_fp : Tw u = u := hfix
    have hu_eq : F u = w := by
      have hsub0 : P (F u - w) = 0 := sub_eq_self.mp hu_fp
      have h0 : P (F u - w) = P 0 := by rw [hsub0, map_zero]
      exact sub_eq_zero.mp (hPinj h0)
    have hu_lt : ‖u‖ < R := by rw [← hu_fp]; exact hmaps_strict u huB
    refine ⟨u, ⟨hu_lt, hu_eq⟩, ?_⟩
    intro u' hu'_le hu'_eq
    have hu'B : u' ∈ B := by simpa [B, Metric.mem_closedBall] using hu'_le
    have hu'_fp : Tw u' = u' := by simp [Tw, hu'_eq]
    have hdist : ‖u' - u‖ ≤ c * ‖u' - u‖ := by
      have h1 := hLip u huB u' hu'B
      rwa [hu'_fp, hu_fp] at h1
    have hpos : 0 < 1 - c := by linarith
    have hnorm0 : ‖u' - u‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  let ψ : VecN n → VecN n := fun w =>
    if hw : ‖w‖ < ρOpen then Classical.choose (hex hw) else 0
  have hsel : ∀ {w : VecN n} (hw : ‖w‖ < ρOpen),
      (‖ψ w‖ < R ∧ F (ψ w) = w) ∧
        ∀ u' : VecN n, ‖u'‖ ≤ R → F u' = w → u' = ψ w := by
    intro w hw
    have hs := Classical.choose_spec (hex hw)
    simpa [ψ, hw] using hs
  refine ⟨ψ, ?_⟩
  intro w hw
  obtain ⟨⟨hu_lt, hu_eq⟩, hunique⟩ := hsel hw
  let u0 : VecN n := ψ w
  have hu_le : ‖u0‖ ≤ R := hu_lt.le
  have hbij : Function.Bijective (fderiv ℝ F u0) :=
    linear_bijective_of_defect_lt_one hc1 (hDef u0 hu_le)
  let eqv := equivOfDefectLtOne P (fderiv ℝ F u0) hc1 (hDef u0 hu_le)
  have hstrict : HasStrictFDerivAt F (eqv : VecN n →L[ℝ] VecN n) u0 := by
    rw [equivOfDefectLtOne_toCLM]
    exact (hAn u0 hu_le).hasStrictFDerivAt
  let e := hstrict.toOpenPartialHomeomorph F
  have hmem_src : u0 ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have he_coe : (e : VecN n → VecN n) = F := hstrict.toOpenPartialHomeomorph_coe
  have he_apply : e u0 = w := by rw [he_coe]; exact hu_eq
  have hmem_tgt : w ∈ e.target := by rw [← he_apply]; exact e.map_source hmem_src
  have han_symm : AnalyticAt ℝ e.symm w := by
    have han0 : AnalyticAt ℝ (e : VecN n → VecN n) u0 := by
      rw [he_coe]; exact hAn u0 hu_le
    have hf0 : fderiv ℝ (e : VecN n → VecN n) u0 = (eqv : VecN n →L[ℝ] VecN n) := by
      rw [he_coe, equivOfDefectLtOne_toCLM]
    have h1 := e.analyticAt_symm' hmem_src han0 hf0
    rwa [he_apply] at h1
  have hsymm_at : e.symm w = u0 := by
    rw [← he_apply]
    exact e.left_inv hmem_src
  have hcont_symm : ContinuousAt e.symm w := e.continuousAt_symm hmem_tgt
  have hopen_R : IsOpen {u : VecN n | ‖u‖ < R} := isOpen_lt continuous_norm continuous_const
  have hopen_W : IsOpen {v : VecN n | ‖v‖ < ρOpen} := isOpen_lt continuous_norm continuous_const
  have hev_W : ∀ᶠ v in nhds w, ‖v‖ < ρOpen := hopen_W.mem_nhds hw
  have hev_tgt : ∀ᶠ v in nhds w, v ∈ e.target := e.open_target.mem_nhds hmem_tgt
  have hev_R : ∀ᶠ v in nhds w, ‖e.symm v‖ < R :=
    hcont_symm.eventually (hopen_R.mem_nhds (by simpa [hsymm_at] using hu_lt))
  have hev_eq : e.symm =ᶠ[nhds w] ψ := by
    filter_upwards [hev_W, hev_tgt, hev_R] with v hvW hvt hvR
    have hFv : F (e.symm v) = v := by rw [← he_coe]; exact e.right_inv hvt
    exact (hsel hvW).2 (e.symm v) hvR.le hFv
  exact ⟨hu_lt, hu_eq, hunique, hbij, han_symm.congr hev_eq⟩

/-- **Master Weighted Box Contraction and Real-Analytic Local Inverse Theorem**:
Applies to any dimension `n`, any positive weight vector `wt : Fin n → ℝ` (use `fun _ => 1` for
unweighted `ℓ_∞` boxes), any contraction factor `c < 1`, and any closed target ball
`∀ j, |y j - yStar j| ≤ ρ` satisfying `η + M * ρ < (1 - c) * R`. -/
theorem weighted_box_analytic_inverse {n : ℕ}
    (z₀ yStar : VecN n) (wt : Fin n → ℝ) (hwt : ∀ i, 0 < wt i)
    (Φ : VecN n → VecN n) (A : Matrix (Fin n) (Fin n) ℝ)
    {R c η M ρ : ℝ}
    (hR : 0 < R) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hη : 0 ≤ η) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hbudget : η + M * ρ < (1 - c) * R)
    (hAn : ∀ z : VecN n, (∀ i, |z i - z₀ i| ≤ R * wt i) → AnalyticAt ℝ Φ z)
    (hA_norm : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ M * wt i)
    (hRes : ∀ i : Fin n, |(A *ᵥ (Φ z₀ - yStar)) i| ≤ η * wt i)
    (hDef : ∀ z : VecN n, (∀ i, |z i - z₀ i| ≤ R * wt i) → ∀ i : Fin n,
      ∑ k : Fin n,
        |(if i = k then (1 : ℝ) else 0) -
          ∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p| * wt k ≤ c * wt i) :
    ∃ (ρOpen : ℝ) (ψ : VecN n → VecN n),
      ρ < ρOpen ∧
      ∀ y : VecN n, (∀ j, |y j - yStar j| < ρOpen) →
        (∀ i, |ψ y i - z₀ i| < R * wt i) ∧
        Φ (ψ y) = y ∧
        (∀ z' : VecN n, (∀ i, |z' i - z₀ i| ≤ R * wt i) → Φ z' = y → z' = ψ y) ∧
        Function.Bijective (fderiv ℝ Φ (ψ y)) ∧
        AnalyticAt ℝ ψ y := by
  let Sw := diagEquiv wt hwt
  let F : VecN n → VecN n := fun u => Φ (z₀ + Sw u) - yStar
  let P : VecN n →L[ℝ] VecN n := Sw.symm.toContinuousLinearMap.comp (clmOfMatrix A)
  let gap : ℝ := (1 - c) * R - (η + M * ρ)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let ρOpen : ℝ := ρ + gap / (2 * (M + 1))
  have hρ_lt : ρ < ρOpen := by
    dsimp [ρOpen]
    have : 0 < gap / (2 * (M + 1)) := div_pos hgap (by linarith)
    linarith
  have hρOpen_pos : 0 < ρOpen := lt_of_le_of_lt hρ hρ_lt
  have hbudget_open : η + M * ρOpen < (1 - c) * R := by
    have hMdiv : M * (gap / (2 * (M + 1))) ≤ gap / 2 := by
      have h1 : M * gap ≤ (M + 1) * gap := mul_le_mul_of_nonneg_right (by linarith) hgap.le
      have hpos2 : 0 < 2 * (M + 1) := by linarith
      calc M * (gap / (2 * (M + 1)))
          = (M * gap) / (2 * (M + 1)) := by ring
        _ ≤ ((M + 1) * gap) / (2 * (M + 1)) := div_le_div_of_nonneg_right h1 hpos2.le
        _ = gap / 2 := by
            have hne : M + 1 ≠ 0 := by linarith
            field_simp [hne]
    dsimp [ρOpen]
    linarith
  have hu_in_wbox : ∀ {u : VecN n}, ‖u‖ ≤ R → ∀ i, |(z₀ + Sw u) i - z₀ i| ≤ R * wt i := by
    intro u hu i
    have hi : |u i| ≤ R := (norm_le_pi_norm u i).trans hu
    have h1 : (z₀ + Sw u) i - z₀ i = wt i * u i := by simp [Sw]
    rw [h1, abs_mul, abs_of_pos (hwt i), mul_comm]
    exact mul_le_mul_of_nonneg_right hi (hwt i).le
  have hF_an : ∀ u : VecN n, ‖u‖ ≤ R → AnalyticAt ℝ F u := by
    intro u hu
    have haff : AnalyticAt ℝ (fun v : VecN n => z₀ + Sw.toContinuousLinearMap v) u :=
      analyticAt_const.add (Sw.toContinuousLinearMap.analyticAt u)
    have hcomp : AnalyticAt ℝ (Φ ∘ fun v : VecN n => z₀ + Sw.toContinuousLinearMap v) u :=
      AnalyticAt.comp (hAn (z₀ + Sw u) (hu_in_wbox hu)) haff
    exact hcomp.sub analyticAt_const
  have hP_norm : ‖P‖ ≤ M := by
    refine opNorm_le_of_row_sum_le P hM (fun i => ?_)
    have hsum : (∑ j : Fin n, |(P (Pi.single j 1)) i|) =
        (∑ j : Fin n, |A i j|) / wt i := by
      rw [finset_sum_div _ _ _]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hPj : (P (Pi.single j 1)) i = A i j / wt i := by
        dsimp [P, Sw]
        simp [Pi.single_apply]
      rw [hPj, abs_div, abs_of_pos (hwt i)]
    rw [hsum, div_le_iff₀ (hwt i)]
    exact hA_norm i
  have hRes_norm : ‖P (F 0)‖ ≤ η := by
    rw [pi_norm_le_iff_of_nonneg hη]
    intro i
    have hF0 : F 0 = Φ z₀ - yStar := by simp [F]
    rw [hF0]
    have hPi : (P (Φ z₀ - yStar)) i = (A *ᵥ (Φ z₀ - yStar)) i / wt i := by
      dsimp [P, Sw]; rfl
    change |(P (Φ z₀ - yStar)) i| ≤ η
    rw [hPi, abs_div, abs_of_pos (hwt i), div_le_iff₀ (hwt i)]
    exact hRes i
  have hDef_norm : ∀ u : VecN n, ‖u‖ ≤ R →
      ‖ContinuousLinearMap.id ℝ (VecN n) - P.comp (fderiv ℝ F u)‖ ≤ c := by
    intro u hu
    let z := z₀ + Sw u
    have hz : ∀ i, |z i - z₀ i| ≤ R * wt i := hu_in_wbox hu
    have hfderiv_F : fderiv ℝ F u = (fderiv ℝ Φ z).comp Sw.toContinuousLinearMap := by
      have haff : HasFDerivAt (fun v : VecN n => z₀ + Sw v) Sw.toContinuousLinearMap u := by
        simpa using (hasFDerivAt_const z₀ u).add Sw.toContinuousLinearMap.hasFDerivAt
      have hΦd : HasFDerivAt Φ (fderiv ℝ Φ z) z := (hAn z hz).differentiableAt.hasFDerivAt
      have hcomp : HasFDerivAt (fun v : VecN n => Φ (z₀ + Sw v))
          ((fderiv ℝ Φ z).comp Sw.toContinuousLinearMap) u := hΦd.comp u haff
      have hsub : HasFDerivAt F ((fderiv ℝ Φ z).comp Sw.toContinuousLinearMap) u := by
        simpa [F] using hcomp.sub (hasFDerivAt_const yStar u)
      exact hsub.fderiv
    rw [hfderiv_F]
    refine opNorm_le_of_row_sum_le _ hc0 (fun i => ?_)
    have hrow : (∑ k : Fin n,
        |((ContinuousLinearMap.id ℝ (VecN n) -
            P.comp ((fderiv ℝ Φ z).comp Sw.toContinuousLinearMap)) (Pi.single k 1)) i|) =
        (∑ k : Fin n,
          |(if i = k then (1 : ℝ) else 0) -
            ∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p| * wt k) / wt i := by
      rw [finset_sum_div _ _ _]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hSw_single : Sw.toContinuousLinearMap (Pi.single k (1 : ℝ)) = wt k • Pi.single k (1 : ℝ) := by
        ext p; dsimp [Sw]; by_cases hp : p = k <;> simp [hp]
      have hentry : ((ContinuousLinearMap.id ℝ (VecN n) -
            P.comp ((fderiv ℝ Φ z).comp Sw.toContinuousLinearMap)) (Pi.single k 1)) i =
          ((if i = k then (1 : ℝ) else 0) -
            ∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p) * wt k / wt i := by
        change (Pi.single k (1 : ℝ) : VecN n) i -
          (P ((fderiv ℝ Φ z) (Sw.toContinuousLinearMap (Pi.single k 1)))) i = _
        rw [hSw_single, map_smul]
        have hPapply : (P (wt k • (fderiv ℝ Φ z) (Pi.single k 1))) i =
            wt k * (∑ p : Fin n, A i p * (fderiv ℝ Φ z (Pi.single k 1)) p) / wt i := by
          rw [map_smul]
          dsimp [P, Sw]
          simp only [clmOfMatrix_apply]
          ring
        rw [hPapply, Pi.single_apply]
        have hwt_ne : wt i ≠ 0 := ne_of_gt (hwt i)
        by_cases hik : i = k
        · subst hik; simp only [↓reduceIte]; field_simp [hwt_ne]
        · simp only [hik, ↓reduceIte]; field_simp [hwt_ne]; ring
      rw [hentry, abs_div, abs_mul, abs_of_pos (hwt k), abs_of_pos (hwt i)]
    rw [hrow, div_le_iff₀ (hwt i)]
    exact hDef z hz i
  obtain ⟨ψ0, hψ0⟩ := unweighted_box_analytic_inverse F P hR hc0 hc1 hη hM hρOpen_pos
    hbudget_open hF_an hP_norm hRes_norm hDef_norm
  let ψ : VecN n → VecN n := fun y => z₀ + Sw (ψ0 (y - yStar))
  refine ⟨ρOpen, ψ, hρ_lt, ?_⟩
  intro y hy
  have hw_lt : ‖y - yStar‖ < ρOpen := by
    by_cases hn : n = 0
    · subst hn
      have h0 : ‖y - yStar‖ = 0 := by
        refine le_antisymm ?_ (norm_nonneg _)
        rw [pi_norm_le_iff_of_nonneg le_rfl]
        intro j; exact Fin.elim0 j
      rwa [h0]
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
        have hpos : 0 < n := Nat.pos_of_ne_zero hn
        exact ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      let M' := Finset.univ.sup' hne (fun j : Fin n => |y j - yStar j|)
      have hM'0 : 0 ≤ M' := by
        obtain ⟨j0, hj0⟩ := hne
        exact (abs_nonneg _).trans (Finset.le_sup' (fun j : Fin n => |y j - yStar j|) hj0)
      have hle : ‖y - yStar‖ ≤ M' := by
        rw [pi_norm_le_iff_of_nonneg hM'0]
        intro j
        exact Finset.le_sup' (fun k : Fin n => |y k - yStar k|) (Finset.mem_univ j)
      have hlt : M' < ρOpen := (Finset.sup'_lt_iff hne).mpr fun j _ => hy j
      exact hle.trans_lt hlt
  obtain ⟨hu_lt, hFu, hunique, hbijF, han_ψ0⟩ := hψ0 (y - yStar) hw_lt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi : |ψ0 (y - yStar) i| < R := (norm_le_pi_norm _ i).trans_lt hu_lt
    have h1 : ψ y i - z₀ i = wt i * ψ0 (y - yStar) i := by simp [ψ, Sw]
    rw [h1, abs_mul, abs_of_pos (hwt i), mul_comm]
    exact mul_lt_mul_of_pos_right hi (hwt i)
  · have h1 : Φ (ψ y) - yStar = y - yStar := hFu
    exact sub_left_inj.mp h1
  · intro z' hz' hΦz'
    let u' : VecN n := Sw.symm (z' - z₀)
    have hz'_eq : z' = z₀ + Sw u' := by
      dsimp [u']; rw [Sw.apply_symm_apply]; abel
    have hu'_le : ‖u'‖ ≤ R := by
      rw [pi_norm_le_iff_of_nonneg hR.le]
      intro i
      change |(z' i - z₀ i) / wt i| ≤ R
      rw [abs_div, abs_of_pos (hwt i), div_le_iff₀ (hwt i)]
      exact hz' i
    have hFu' : F u' = y - yStar := by
      dsimp [F]
      rw [← hz'_eq, hΦz']
    have hu'_eq : u' = ψ0 (y - yStar) := hunique u' hu'_le hFu'
    rw [hz'_eq, hu'_eq]
  · have hz_in : ∀ i, |ψ y i - z₀ i| ≤ R * wt i := by
      intro i
      have hi : |ψ0 (y - yStar) i| ≤ R := (norm_le_pi_norm _ i).trans hu_lt.le
      have h1 : ψ y i - z₀ i = wt i * ψ0 (y - yStar) i := by simp [ψ, Sw]
      rw [h1, abs_mul, abs_of_pos (hwt i), mul_comm]
      exact mul_le_mul_of_nonneg_right hi (hwt i).le
    have hfderiv_F : fderiv ℝ F (ψ0 (y - yStar)) =
        (fderiv ℝ Φ (ψ y)).comp Sw.toContinuousLinearMap := by
      have haff : HasFDerivAt (fun v : VecN n => z₀ + Sw v) Sw.toContinuousLinearMap (ψ0 (y - yStar)) := by
        simpa using (hasFDerivAt_const z₀ _).add Sw.toContinuousLinearMap.hasFDerivAt
      have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (ψ y)) (ψ y) := (hAn (ψ y) hz_in).differentiableAt.hasFDerivAt
      have hcomp : HasFDerivAt (fun v : VecN n => Φ (z₀ + Sw v))
          ((fderiv ℝ Φ (ψ y)).comp Sw.toContinuousLinearMap) (ψ0 (y - yStar)) := hΦd.comp (ψ0 (y - yStar)) haff
      have hsub : HasFDerivAt F ((fderiv ℝ Φ (ψ y)).comp Sw.toContinuousLinearMap) (ψ0 (y - yStar)) := by
        simpa [F] using hcomp.sub (hasFDerivAt_const yStar _)
      exact hsub.fderiv
    have hcomp_bij : Function.Bijective ((fderiv ℝ Φ (ψ y)).comp Sw.toContinuousLinearMap) := by
      rwa [← hfderiv_F]
    constructor
    · intro u1 u2 hu
      obtain ⟨v1, rfl⟩ := Sw.surjective u1
      obtain ⟨v2, rfl⟩ := Sw.surjective u2
      exact congrArg Sw (hcomp_bij.1 hu)
    · intro w0
      obtain ⟨v0, hv0⟩ := hcomp_bij.2 w0
      exact ⟨Sw v0, hv0⟩
  · have hsub_an : AnalyticAt ℝ (fun v : VecN n => v - yStar) y :=
      analyticAt_id.sub analyticAt_const
    have hcomp1 : AnalyticAt ℝ (ψ0 ∘ fun v : VecN n => v - yStar) y :=
      AnalyticAt.comp han_ψ0 hsub_an
    have hcomp2 : AnalyticAt ℝ (Sw.toContinuousLinearMap ∘ (ψ0 ∘ fun v : VecN n => v - yStar)) y :=
      AnalyticAt.comp (Sw.toContinuousLinearMap.analyticAt (ψ0 (y - yStar))) hcomp1
    exact analyticAt_const.add hcomp2

end
end Ch6Upper.BoxInverse
