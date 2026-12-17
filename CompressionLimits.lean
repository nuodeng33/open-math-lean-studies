module

public import CompressionWeights
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! Every positive physical solution near compression converges to the
same nonzero constant. This is a compactness proof, not an IFT assumption. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators

namespace IE28
noncomputable section

private theorem weightedFiniteLimit {α ι : Type*} {l : Filter α} [Fintype ι] [DecidableEq ι]
    {d : α → ι → ℝ} {d₀ : ι → ℝ} {A : α → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ}
    (hD : Tendsto d l (𝓝 d₀)) (hA : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun n => diagonal (d n) * A n) l (𝓝 (diagonal d₀ * A₀)) := by
  have H : Continuous (fun p : (ι → ℝ) × Matrix ι ι ℝ => diagonal p.1 * p.2) :=
    continuous_fst.matrix_diagonal.matrix_mul continuous_snd
  exact H.continuousAt.tendsto.comp (hD.prodMk_nhds hA)

set_option maxHeartbeats 800000 in
theorem compressed_normalized_limit {n : ℕ} (C : SeparatedOrdinary (n+1))
    (d : ℕ → Fin (n+1) → ℝ) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ' : ∀ᶠ k in atTop, 0 < δ k)
    (hd : ∀ k i, 0 < d k i)
    (hS : ∀ᶠ k in atTop, (diagonal (d k)*physicalK (compressedNodes C.x (δ k))).charpoly =
      (X-1)^(n+1)) :
    Tendsto (fun k => ‖d k‖⁻¹ • d k) atTop (𝓝 (1 : Fin (n+1) → ℝ)) := by
  let P : ℝ := 1/(Nat.factorial (n+1) : ℝ)
  have hp : 0 < P := by positivity
  have hp1 : P ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast Nat.factorial_pos (n+1)
  have hP := compressed_product_limit C.x C.increasing.injective d δ hδ
    (hδ'.mono (fun _ h => h.ne')) hS
  have hb : ∀ᶠ k in atTop, P/2 ≤ ‖d k‖ :=
    positive_norm_bound_from_product d (fun k i => (hd k i).le) (by linarith)
      ((hP.eventually (eventually_gt_nhds (by linarith : P/2 < P))).mono (fun _ h => h.le))
  let u := fun k => ‖d k‖⁻¹ • d k
  have hn (k : ℕ) : 0 < ‖d k‖ := norm_pos_iff.mpr
    (fun h => (hd k 0).ne' (congrFun h 0))
  have hu (k : ℕ) : ‖u k‖ = 1 := by
    dsimp only [u]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hn k).le),inv_mul_cancel₀ (hn k).ne']
  have hnon (k : ℕ) (i : Fin (n+1)) : 0 ≤ u k i := mul_nonneg (inv_nonneg.mpr (hn k).le) (hd k i).le
  have hNorm : Tendsto (fun k => δ k/‖d k‖) atTop (𝓝 0) := by
    have hUL : Tendsto (fun k => δ k/(P/2)) atTop (𝓝 0) := by simpa using hδ.div_const (P/2)
    apply squeeze_zero' _ _ hUL
    · exact hδ'.mono (fun k hk => div_nonneg hk.le (hn k).le)
    · filter_upwards [hδ',hb] with k hk hb
      exact div_le_div_of_nonneg_left hk.le (by linarith) hb
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨p,_,ms,hms,hlim⟩ := (isCompact_closedBall (0 : Fin (n+1) → ℝ) 1).tendsto_subseq
    (x := u ∘ ns) (fun k => by simpa only [Metric.mem_closedBall,dist_zero_right,Function.comp_apply]
      using (hu (ns k)).le)
  change Tendsto (fun k : ℕ => u (ns (ms k))) atTop (𝓝 p) at hlim
  have hi := hns.comp hms.tendsto_atTop
  have hA : Tendsto (fun k => compressedK C.x (δ (ns (ms k)))) atTop (𝓝 (ordinaryL C.x)) :=
    (compressedK_tendsto C.x).comp (hδ.comp hi)
  have hB : Tendsto (fun k => diagonal (u (ns (ms k))) * compressedK C.x (δ (ns (ms k))))
      atTop (𝓝 (diagonal p * ordinaryL C.x)) := by
    exact weightedFiniteLimit (d := fun k => u (ns (ms k)))
      (A := fun k => compressedK C.x (δ (ns (ms k)))) hlim hA
  let A (k : ℕ) := diagonal (d (ns (ms k))) * physicalK (compressedNodes C.x (δ (ns (ms k))))
  have hEq : ∀ᶠ k in atTop, diagonal (u (ns (ms k))) * compressedK C.x (δ (ns (ms k))) =
      (δ (ns (ms k))/‖d (ns (ms k))‖) • A k := by
    filter_upwards [hi.eventually hδ'] with k hk
    have hk' : δ (ns (ms k)) ≠ 0 := hk.ne'
    rw [← K_compression_identity C.x hk']
    simp only [A,u,Matrix.diagonal_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,div_eq_mul_inv]
  have hC (j : ℕ) : Tendsto (fun k => (A k).charpolyRev.coeff j) atTop
      (𝓝 (((X-1 : ℝ[X])^(n+1)).reverse.coeff j)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hi.eventually hS] with k hk
    rw [← Matrix.reverse_charpoly,show (A k).charpoly = (X-1)^(n+1) from hk]
  have hzero := zero_spectrum_normalized_limit (hNorm.comp hi) (hB.congr' hEq) hC
  have hp₀ (i : Fin (n+1)) : 0 ≤ p i :=
    ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun k => hnon _ i)
  have hpN : ‖p‖ = 1 := tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hlim)
    (tendsto_const_nhds.congr (fun k => (hu _).symm))
  have hpnz : ∃ i, p i ≠ 0 := by
    by_contra! H
    have hZ : p = 0 := funext H
    simp [hZ] at hpN
  have hpPos := positive_of_proper_minors (ordinaryL C.x) p hp₀ hpnz C.minors hzero
  obtain ⟨r,hr⟩ := C.rigid p hpPos hzero
  have hPConst : p = r • (1 : Fin (n+1) → ℝ) := by
    funext i
    simpa using hr i
  have hrPos : 0 < r := hr 0 ▸ hpPos 0
  rw [hPConst,norm_smul,Real.norm_of_nonneg hrPos.le,norm_one,mul_one] at hpN
  refine ⟨ms,?_⟩
  rw [← show p = 1 from by rw [hPConst,hpN,one_smul]]
  exact hlim

#print axioms IE28.compressed_normalized_limit

end
end IE28
