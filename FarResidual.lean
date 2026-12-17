module

public import FarImplicit

@[expose] public section

/-! The remaining local equation of §2 in the actual physical notation.
If its nonconstant root is excluded in the positive quadrant, all positive
physical row scalings are constant. No Taylor or sign premise is hidden. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

def reducedBorder {n : ℕ} (c : Fin (n+1) → ℝ) (g : ℝ × ℝ → Fin n → ℝ) (p : ℝ × ℝ) : ℝ :=
  plusCoefficient (actualBorderMatrix c (g p,p)) (n+1)

theorem constant_border_matrix {n : ℕ} (c : Fin (n+1) → ℝ) {t : ℝ}
    (ht : t ≠ 0) (hg : ∀ i, 1-t*c i ≠ 0) :
    actualBorderMatrix c (1,(t,t)) = ordinaryL (distantNodes c t) := by
  rw [ordinary_distantBlock c ht hg]
  unfold actualBorderMatrix
  have H : Fin.cons (α := fun _ : Fin (n+1) => ℝ) 1 (1 : Fin n → ℝ) =
      (fun _ => (1 : ℝ)) := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  rw [H]

theorem constant_branch_in_far_graph {n : ℕ} (c : Fin (n+1) → ℝ)
    (hc : Function.Injective c) (g : ℝ × ℝ → Fin n → ℝ)
    (hgraph : ∀ᶠ z in 𝓝 ((1 : Fin n → ℝ),(0,0)),
      actualBorderEq c z = 0 ↔ z.1 = g z.2) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, g (t,t) = 1 ∧ reducedBorder c g (t,t) = 0 := by
  have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htt : Tendsto (fun t : ℝ => ((1 : Fin n → ℝ),(t,t))) (𝓝[>] 0)
      (𝓝 ((1 : Fin n → ℝ),(0,0))) :=
    tendsto_const_nhds.prodMk_nhds (hh.prodMk_nhds hh)
  have hgt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [htt.eventually hgraph, hgt,
    (eventually_distant_guards c).filter_mono nhdsWithin_le_nhds] with t ht hpos hg
  have hp : (actualBorderMatrix c (1,(t,t))).charpoly = X ^ Fintype.card (Fin (n+1) ⊕ Unit) := by
    rw [constant_border_matrix c hpos.ne' hg]
    exact ordinaryL_charpoly _ (distantNodes_injective c hc hpos.ne' hg)
  have h₁ : actualBorderEq c (1,(t,t)) = 0 := by
    funext j
    exact plusCoefficient_zero_of_zero_spectrum _ hp (Nat.succ_ne_zero j.val)
  have hc' : g (t,t) = 1 := (ht.mp h₁).symm
  refine ⟨hc', ?_⟩
  unfold reducedBorder
  rw [hc']
  exact plusCoefficient_zero_of_zero_spectrum _ hp (Nat.succ_ne_zero n)

theorem normalized_actual_border {n : ℕ} (c d : Fin (n+1) → ℝ) (e t : ℝ)
    (hd : d 0 ≠ 0) (ht : t ≠ 0) (hguard : ∀ i, 1-t*c i ≠ 0) :
    actualBorderMatrix c ((fun i => d i.succ / d 0),(t,t*e/d 0)) =
      (d 0)⁻¹ • (diagonal (distantWeights d e) * ordinaryL (distantNodes c t)) := by
  have hsz : diagonal (distantWeights d e) * ordinaryL (distantNodes c t) =
      diagonal (distantWeights d (t*e)) * distantBlock (ordinaryL c) c 0 t := by
    rw [ordinary_distantBlock c ht hguard]
    have H := scaled_distantBlock (ordinaryL c) c d 0 t (t*e) ht
    rw [mul_comm t, mul_div_cancel_right₀ _ ht, mul_comm e] at H
    exact H
  have hw : distantWeights (Fin.cons 1 (fun i => d i.succ / d 0)) (t*e/d 0) =
      (d 0)⁻¹ • distantWeights d (t*e) := by
    funext i
    cases i with
    | inl j =>
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa [distantWeights] using (inv_mul_cancel₀ hd).symm
      · simp [distantWeights, div_eq_mul_inv, mul_comm]
    | inr j => simp [distantWeights, div_eq_mul_inv, mul_comm]
  rw [actualBorderMatrix, hsz]
  change diagonal (distantWeights (Fin.cons 1 (fun i => d i.succ / d 0)) (t*e/d 0)) *
    distantBlock (ordinaryL c) c 0 t = _
  rw [hw, Matrix.diagonal_smul, Matrix.smul_mul]

theorem physical_far_rigidity_from_sign {n : ℕ} (c : Fin (n+1) → ℝ)
    (hc : Function.Injective c) (g : ℝ × ℝ → Fin n → ℝ)
    (hgraph : ∀ᶠ z in 𝓝 ((1 : Fin n → ℝ),(0,0)),
      actualBorderEq c z = 0 ↔ z.1 = g z.2)
    (hminors : ∀ s : Set (Fin (n+1)), s.Nonempty → s ≠ Set.univ →
      principalMinor (ordinaryL c) s ≠ 0)
    (hold : ∀ p : Fin (n+1) → ℝ, (∀ i, 0 < p i) →
      (diagonal p * ordinaryL c).charpoly = X ^ Fintype.card (Fin (n+1)) → ∃ a, ∀ i, p i = a)
    (hsign : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0),
      0 < p.1 → 0 < p.2 → reducedBorder c g p = 0 → p.2 = p.1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d : Fin (n+1) → ℝ, ∀ e : ℝ,
      (∀ i, 0 < d i) → 0 < e →
      (diagonal (distantWeights d e) * ordinaryL (distantNodes c t)).charpoly =
        X ^ Fintype.card (Fin (n+1) ⊕ Unit) →
      (∀ i, d i = d 0) ∧ e = d 0 := by
  classical
  by_contra H
  obtain ⟨t,ht,hseq⟩ := exists_seq_forall_of_frequently (Filter.not_eventually.mp H)
  simp only [not_forall] at hseq
  choose d e hd he hphys hnon using hseq
  have htlim : Tendsto t atTop (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have htpos : ∀ᶠ k : ℕ in atTop, 0 < t k :=
    ht.eventually (self_mem_nhdsWithin : ∀ᶠ y : ℝ in 𝓝[>] 0, y ∈ Set.Ioi 0)
  obtain ⟨hdlim,hblim⟩ :=
    physical_distant_L_normalize c d e t 0 htlim htpos hd he (Eventually.of_forall hphys) hminors hold
  let u (k : ℕ) : Fin n → ℝ := fun i => d k i.succ / d k 0
  let b (k : ℕ) : ℝ := t k * e k / d k 0
  have hu : Tendsto u atTop (𝓝 (1 : Fin n → ℝ)) :=
    tendsto_pi_nhds.mpr (fun i => hdlim i.succ)
  have hp : Tendsto (fun k => (t k,b k)) atTop (𝓝 (0,0)) := htlim.prodMk_nhds hblim
  have hG := (hu.prodMk_nhds hp).eventually hgraph
  have hS := hp.eventually hsign
  have hC := ht.eventually (constant_branch_in_far_graph c hc g hgraph)
  have hguard := htlim.eventually (eventually_distant_guards c)
  have hAll : ∀ᶠ k : ℕ in atTop, (∀ i, d k i = d k 0) ∧ e k = d k 0 := by
    filter_upwards [hG,hS,hC,htpos,hguard] with k hG hS hC htpos hguard
    have Hc : (actualBorderMatrix c (u k,(t k,b k))).charpoly =
        X ^ Fintype.card (Fin (n+1) ⊕ Unit) := by
      rw [normalized_actual_border c (d k) (e k) (t k) (hd k 0).ne' htpos.ne' hguard]
      exact zero_charpoly_smul _ _ (hphys k)
    have hEq : actualBorderEq c (u k,(t k,b k)) = 0 := by
      funext j
      exact plusCoefficient_zero_of_zero_spectrum _ Hc (Nat.succ_ne_zero j.val)
    have hU : u k = g (t k,b k) := hG.mp hEq
    have hR : reducedBorder c g (t k,b k) = 0 := by
      unfold reducedBorder
      rw [← hU]
      exact plusCoefficient_zero_of_zero_spectrum _ Hc (Nat.succ_ne_zero n)
    have hB : b k = t k := hS htpos (div_pos (mul_pos htpos (he k)) (hd k 0)) hR
    have hUk : u k = 1 := by rw [hU, hB, hC.1]
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      have h := congrFun hUk j
      change d k j.succ / d k 0 = 1 at h
      exact (div_eq_one_iff_eq (hd k 0).ne').mp h
    · have H : t k * e k / d k 0 = t k := hB
      have hh := (div_eq_iff (hd k 0).ne').mp H
      exact mul_left_cancel₀ htpos.ne' hh
  obtain ⟨k,hk⟩ := hAll.exists
  exact hnon k hk

#print axioms IE28.constant_branch_in_far_graph
#print axioms IE28.physical_far_rigidity_from_sign

end
end IE28
