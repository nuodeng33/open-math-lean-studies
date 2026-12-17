module

public import MAISDecayObjective

@[expose] public section

/-! Radial pairing of every element of the full Clarke hull of the actual
energy, including nonsmooth points. We identify a differential with its dual
action, so no choice of inner product on product types is implicit. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology

/-- Closed convex hull of all limits of ordinary differentials at x.
The closure in the product retains the dependence of the base point on the
differential; this is not an independently chosen activation mask. -/
def clarkeHull {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : W → ℝ) (x : W) : Set (W →L[ℝ] ℝ) :=
  closure (convexHull ℝ {p | (x, p) ∈
    closure {z : W × (W →L[ℝ] ℝ) | HasFDerivAt f z.2 z.1}})

/-- Passing a continuous radial identity from ordinary derivatives to the
entire Clarke hull needs no choice of chamber at the base point. -/
theorem clarke_radial_transfer {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f r : W → ℝ} (hc : Continuous r)
    (hd : ∀ y (q : W →L[ℝ] ℝ), HasFDerivAt f q y → q y = r y) (x : W) {p : W →L[ℝ] ℝ}
    (hp : p ∈ clarkeHull f x) : p x = r x := by
  have graph : closure {z : W × (W →L[ℝ] ℝ) | HasFDerivAt f z.2 z.1} ⊆
      {z : W × (W →L[ℝ] ℝ) | z.2 z.1 = r z.1} :=
    closure_minimal (fun z hz => hd _ _ hz)
      (isClosed_eq (by fun_prop) (hc.comp continuous_fst))
  have hcv : Convex ℝ {q : W →L[ℝ] ℝ | q x = r x} := by
    intro a ha b hb u v _ _ huv
    change a x = r x at ha
    change b x = r x at hb
    change (u • a + v • b) x = r x
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ha, hb, ← add_smul, huv, one_smul]
  have hh : clarkeHull f x ⊆ {q : W →L[ℝ] ℝ | q x = r x} :=
    closure_minimal (convexHull_min (fun q hq => graph (show (x,q) ∈ _ from hq)) hcv)
      (isClosed_eq (by fun_prop) continuous_const)
  exact hh hp

abbrev Weights (ι G : Type*) := (ι → G → ℝ) × (ι → G → ℝ) × (ι → G → ℝ)
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]

def energy (rate : ℝ) (x : Weights ι G) := decayObjective rate x.1 x.2.1 x.2.2

def radialCE (z : G → ℝ) (label : G) :=
  (∑ c, Real.exp (z c) * z c) / (∑ c, Real.exp (z c)) - z label

def radialPair (rate : ℝ) (x : Weights ι G) :=
  2 * (tableMean (fun a b => radialCE (networkLogits x.1 x.2.1 x.2.2 a b) (a*b))
    + rate * networkSqNorm x.1 x.2.1 x.2.2)


theorem radialPair_continuous (rate : ℝ) :
    Continuous (radialPair (ι := ι) (G := G) rate) := by
  have hrow (a b : G) : Continuous (fun x : Weights ι G =>
      radialCE (networkLogits x.1 x.2.1 x.2.2 a b) (a*b)) := by
    unfold radialCE networkLogits
    apply Continuous.sub _ (by fun_prop)
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun _ => (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  unfold radialPair tableMean
  exact continuous_const.mul (((continuous_finsetSum Finset.univ (fun a _ =>
    continuous_finsetSum Finset.univ (fun b _ => hrow a b))).div_const _).add
    (continuous_const.mul MAIS.Decay.continuous_networkSqNorm))

private theorem radialCE_deriv (z : G → ℝ) (label : G) :
    HasDerivAt (fun t : ℝ => crossEntropy (fun c => t * z c) label) (radialCE z label) 1 := by
  have he (c : G) :
      HasDerivAt (fun t : ℝ => Real.exp (t * z c)) (Real.exp (z c) * z c) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).mul_const (z c)).exp
  have hs : HasDerivAt (fun t : ℝ => ∑ c, Real.exp (t * z c))
      (∑ c, Real.exp (z c) * z c) 1 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => he c)
  have h := (hs.log (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne').sub
    ((hasDerivAt_id (1:ℝ)).mul_const (z label))
  rw [show (fun t : ℝ => crossEntropy (fun c => t * z c) label) =
    (fun t : ℝ => Real.log (∑ c, Real.exp (t * z c)) - t * z label) by rfl]
  convert h using 1
  · funext t; rfl
  · simp only [radialCE, one_mul]

private theorem radial_deriv (rate : ℝ) (x : Weights ι G) :
    HasDerivAt (fun s : ℝ => energy rate (s • x)) (radialPair rate x) 1 := by
  let z := networkLogits x.1 x.2.1 x.2.2
  have ht : HasDerivAt
      (fun t : ℝ => ∑ a, ∑ b, crossEntropy (fun c => t * z a b c) (a*b))
      (∑ a, ∑ b, radialCE (z a b) (a*b)) 1 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => radialCE_deriv _ _))
  have hu := (ht.div_const ((Fintype.card G : ℝ)^2)).add
    ((hasDerivAt_id (1:ℝ)).mul_const (rate*networkSqNorm x.1 x.2.1 x.2.2))
  have hs : HasDerivAt (fun s : ℝ => s^2) 2 1 := by
    convert (hasDerivAt_id (1:ℝ)).pow 2 using 1 <;> first | (funext t; rfl) | norm_num [id_eq, Pi.pow_apply]
  have hc : HasDerivAt (fun s : ℝ => logitScaleObjective rate x.1 x.2.1 x.2.2 (s^2))
      (radialPair rate x) 1 := by
    convert hu.comp_of_eq 1 hs (by norm_num) using 1
    · funext t; rfl
    · simp only [radialPair, tableMean, z, one_mul, mul_comm (2:ℝ)]
  apply hc.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ)<1)] with s hs'
  exact (logitScaleObjective_eq_decayObjective rate x.1 x.2.1 x.2.2 hs'.le).symm

/-- Paper's radial identity at all parameters, for the full Clarke hull. -/
theorem clarke_radial_identity (rate : ℝ) (x : Weights ι G) {p : Weights ι G →L[ℝ] ℝ}
    (hp : p ∈ clarkeHull (energy rate) x) : p x = radialPair rate x := by
  refine clarke_radial_transfer (radialPair_continuous rate) ?_ x hp
  intro y q h
  have hpath : HasDerivAt (fun s : ℝ => s • y) y 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const y
  exact (h.comp_hasDerivAt_of_eq 1 hpath (by simp)).unique (radial_deriv rate y)


/-- The tangent inequality at unit scale. Applied to each logit separately,
exp(m-z) ≥ 1+m-z suffices, with m its softmax-weighted mean. -/
private theorem radialCE_lower (z : G → ℝ) (label : G) :
    crossEntropy z label - Real.log (Fintype.card G) ≤ radialCE z label := by
  let S := ∑ c, Real.exp (z c)
  let m := (∑ c, Real.exp (z c)*z c) / S
  have pos : 0 < S := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hp : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hm : S * m = ∑ c, Real.exp (z c)*z c := mul_div_cancel₀ _ pos.ne'
  have hc (c : G) : Real.exp (z c)*m - Real.exp (z c)*z c + Real.exp (z c) ≤ Real.exp m := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (m-z c)) (Real.exp_pos (z c)).le
    rw [← Real.exp_add, add_sub_cancel, mul_add, mul_sub, mul_one] at hh
    exact hh
  have hle : S ≤ (Fintype.card G : ℝ) * Real.exp m := by
    have H := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hc c)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
    change S*m - (∑ c, Real.exp (z c)*z c) + S ≤ _ at H
    rwa [hm, sub_self, zero_add] at H
  have hl := Real.log_le_log pos hle
  rw [Real.log_mul hp.ne' (Real.exp_pos m).ne', Real.log_exp] at hl
  change Real.log S - z label - Real.log _ ≤ m - z label
  linarith


theorem radialPair_energy_bound (rate : ℝ) (x : Weights ι G) :
    2 * (energy rate x - Real.log (Fintype.card G)) ≤ radialPair rate x := by
  have h := MAIS.Decay.tableMean_mono (fun a b =>
    radialCE_lower (networkLogits x.1 x.2.1 x.2.2 a b) (a*b))
  rw [MAIS.Decay.tableMean_sub, MAIS.Decay.tableMean_const] at h
  unfold radialPair energy decayObjective networkCrossEntropy
  linarith only [h]

theorem clarke_radial_bound [Nonempty ι] (rate : ℝ) (x : Weights ι G)
    {p : Weights ι G →L[ℝ] ℝ} (hp : p ∈ clarkeHull (energy rate) x) :
    2 * (rate-decayThreshold G) * networkSqNorm x.1 x.2.1 x.2.2 ≤ p x := by
  rw [clarke_radial_identity rate x hp]
  have h := decayObjective_lower_bound rate (decayThreshold G) x.1 x.2.1 x.2.2
    ((network_bound_iff _).2 ((decayThreshold_le_iff_single_bound _).1 le_rfl) _ _ _)
  apply le_trans _ (radialPair_energy_bound rate x)
  unfold energy
  linarith only [h]

theorem radialPair_strict [Nonempty ι] [Nontrivial G] {rate : ℝ}
    (h : decayThreshold G ≤ rate) (x : Weights ι G) (hx : x ≠ 0) :
    0 < radialPair rate x := by
  have hn : x.1 ≠ 0 ∨ x.2.1 ≠ 0 ∨ x.2.2 ≠ 0 := by
    by_contra! h0
    exact hx (Prod.ext h0.1 (Prod.ext h0.2.1 h0.2.2))
  have hl := decayObjective_exact_threshold_unique (decayThreshold_pos.trans_le h)
    h x.1 x.2.1 x.2.2 hn
  rw [decayObjective_zero] at hl
  exact lt_of_lt_of_le (mul_pos (by norm_num) (sub_pos.mpr hl)) (radialPair_energy_bound rate x)

#print axioms clarke_radial_identity
#print axioms radialPair_energy_bound
#print axioms clarke_radial_bound
#print axioms radialPair_strict
end
end MAIS.Decay
