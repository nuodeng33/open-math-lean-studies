module

public import MAISDecayRigidity
public import MAISDecayVariational

@[expose] public section

/-! Group decay, Proposition 3. Use the model Multiplicative (Fin p) for C_p,
with multiplication given by addition modulo p. -/
namespace MAIS.Decay
noncomputable section

private def ramp (k c : ℕ) := min k (c+1) - (c+1-k)

/-- A function of the triangular counts. The last two counts are both zero. -/
private theorem ramp_sum {p k : ℕ} (hk : p = 2*k+1) (f : ℕ → ℝ) (hf : f 0 = 0) :
    ∑ c ∈ Finset.range p, f (ramp k c) =
      (∑ c ∈ Finset.range (k+1), f c) + ∑ c ∈ Finset.range k, f c := by
  rw [show p = k + (k+1) by omega, Finset.sum_range_add, Finset.sum_range_succ' f k, hf,
    add_zero, Finset.sum_range_succ (fun j => f (ramp k (k+j))) k,
    show ramp k (k+k) = 0 by unfold ramp; omega, hf, add_zero]
  congr 1
  · exact Finset.sum_congr rfl (fun j hj => by
      rw [Finset.mem_range] at hj
      rw [show ramp k j = j+1 by unfold ramp; omega])
  · rw [← Finset.sum_range_reflect f k]
    exact Finset.sum_congr rfl (fun j _ => by
      rw [show ramp k (k+j) = k-1-j by unfold ramp; omega])

private theorem ramp_moments {p k : ℕ} (hk : p = 2*k+1) :
    (∑ c ∈ Finset.range p, (ramp k c : ℝ)) = (k:ℝ)^2 ∧
    (∑ c ∈ Finset.range p, (ramp k c : ℝ)^2) = (2*(k:ℝ)^3+k)/3 := by
  rw [ramp_sum hk (fun i => (i:ℝ)) (by simp), ramp_sum hk (fun i => (i:ℝ)^2) (by simp)]
  clear hk p
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (fun i => (i:ℝ)) (k+1),
      Finset.sum_range_succ (fun i => (i:ℝ)^2) (k+1)]
    simp only [Finset.sum_range_succ, Nat.cast_succ] at ih ⊢
    constructor
    · linarith only [ih.1]
    · linarith only [ih.2]

private abbrev Cp (p : ℕ) := Multiplicative (Fin p)

private theorem cp_sum (p : ℕ) (f : ℕ → ℝ) :
    (∑ c : Cp p, f c.toAdd.val) = ∑ c ∈ Finset.range p, f c := by
  exact (Equiv.sum_comp Multiplicative.toAdd (fun i : Fin p => f i.val)).trans
    (Fin.sum_univ_eq_sum_range f p)

private def cyclicInput {p : ℕ} (k : ℕ) (a : Cp p) : ℝ :=
  if a.toAdd.val < k then 1 else -1

private theorem no_wrap {p k : ℕ} [NeZero p] (hk : p = 2*k+1) (a c : Fin p) :
    (a.val < k ∧ (c-a).val < k) ↔
      (c.val+1-k ≤ a.val ∧ a.val < min k (c.val+1)) := by
  constructor
  · rintro ⟨ha, hd⟩
    have he : (c-a).val + a.val = c.val := by
      rw [← Fin.val_add_eq_of_add_lt (by omega : (c-a).val + a.val < p), sub_add_cancel]
    omega
  · intro h
    rw [Fin.sub_val_of_le (show a ≤ c by omega)]
    omega

private theorem cyclic_profile {p k : ℕ} [NeZero p] (hk : p = 2*k+1) (c : Cp p) :
    fiberProfile (cyclicInput k) (cyclicInput k) c =
      2*(ramp k c.toAdd.val : ℝ) / (p:ℝ)^2 := by
  let P := fun i : ℕ => c.toAdd.val + 1 - k ≤ i ∧ i < min k (c.toAdd.val+1)
  have term (a : Cp p) :
      max 0 (cyclicInput k a + cyclicInput k (a⁻¹*c)) = if P a.toAdd.val then (2:ℝ) else 0 := by
    have h : (a⁻¹*c).toAdd = c.toAdd-a.toAdd :=
      neg_add_eq_sub a.toAdd c.toAdd
    simp only [cyclicInput, h, P, ← no_wrap hk a.toAdd c.toAdd]
    split_ifs <;> norm_num <;> omega
  have range_eq : (Finset.range p).filter P =
      Finset.Ico (c.toAdd.val + 1 - k) (min k (c.toAdd.val+1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, P, Finset.mem_Ico]
    omega
  unfold fiberProfile
  simp only [term, Fintype.card_multiplicative, Fintype.card_fin]
  rw [cp_sum p (fun i => if P i then (2:ℝ) else 0), ← Finset.sum_filter, range_eq,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  unfold ramp
  ring

private theorem cyclic_norm {p k : ℕ} [NeZero p] (hk : p = 2*k+1) :
    sqNorm (center (fiberProfile (G := Cp p) (cyclicInput k) (cyclicInput k))) =
      (((p:ℝ)^2-1)*((p:ℝ)^2+3)) / (12*(p:ℝ)^5) := by
  let q : Cp p → ℝ := fiberProfile (cyclicInput k) (cyclicInput k)
  let t : Cp p → ℝ := fun c => ramp k c.toAdd.val
  have h1 : ∑ c, t c = (k:ℝ)^2 :=
    (cp_sum p (fun i => (ramp k i : ℝ))).trans (ramp_moments hk).1
  have h2 : ∑ c, (t c)^2 = (2*(k:ℝ)^3+k)/3 :=
    (cp_sum p (fun i => (ramp k i : ℝ)^2)).trans (ramp_moments hk).2
  have hq (c : Cp p) : q c = 2*t c / (p:ℝ)^2 := cyclic_profile hk c
  have hc : Fintype.card (Cp p) = p := by simp [Cp]
  have hm : mean q = (2*(k:ℝ)^2/(p:ℝ)^2)/p := by
    simp only [mean, hq, ← Finset.sum_div, ← Finset.mul_sum, h1, hc]
  have pt (c : Cp p) : (center q c)^2 =
      (4/(p:ℝ)^4)*(t c)^2 - (4*mean q/(p:ℝ)^2)*t c + (mean q)^2 := by
    rw [center, hq]
    ring
  change sqNorm (center q) = _
  simp only [sqNorm, pt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, h1, h2, hm]
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  field_simp
  rw [show (p:ℝ) = 2*(k:ℝ)+1 by exact_mod_cast hk]
  ring

/-- Proposition 3 for every odd p ≥ 3, with C_p realized by addition mod p. -/
theorem odd_cyclic_threshold (p : ℕ) [NeZero p] (hp : 3 ≤ p) (ho : Odd p) :
    Real.sqrt (((p:ℝ)^2-1)*((p:ℝ)^2+3)) / (4*Real.sqrt 6*(p:ℝ)^3) ≤
      decayThreshold (Multiplicative (Fin p)) ∧
    decayThreshold (Multiplicative (Fin p)) < 1/(4*Real.sqrt 2*p) := by
  have hc : Fintype.card (Cp p) = p := by simp [Cp]
  haveI : Nontrivial (Cp p) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hc]; omega)
  constructor
  · obtain ⟨k,hk⟩ := ho
    have hu : sqNorm (cyclicInput (p := p) k) = (p:ℝ) := by
      have he (a : Cp p) : (cyclicInput k a)^2 = 1 := by
        unfold cyclicInput
        split <;> norm_num
      simp only [sqNorm, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, mul_one]
    have h := fiberProfile_bound (G := Cp p) (cyclicInput k) (cyclicInput k)
    rw [cyclic_norm hk, hu] at h
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    have hr : 0 ≤ ((p:ℝ)^2-1)*((p:ℝ)^2+3) :=
      mul_nonneg (by nlinarith) (by positivity)
    have hL : 0 < decayThreshold (Multiplicative (Fin p)) := decayThreshold_pos
    apply (sq_le_sq₀ (by positivity) hL.le).mp
    rw [div_pow, Real.sq_sqrt hr, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp at h ⊢
    linarith only [h]
  · have hh := decayThreshold_lt_of_odd (G := Cp p) (hc.symm ▸ ho)
    rwa [universalBound, hc] at hh

/-- Explicit order constants, uniform down to p=3. -/
theorem odd_cyclic_order (p : ℕ) [NeZero p] (hp : 3 ≤ p) (ho : Odd p) :
    (1 / (4 * Real.sqrt 6)) / p ≤ decayThreshold (Multiplicative (Fin p)) ∧
    decayThreshold (Multiplicative (Fin p)) < (1 / (4 * Real.sqrt 2)) / p := by
  obtain ⟨hw, hu⟩ := odd_cyclic_threshold p hp ho
  constructor
  · refine le_trans ?_ hw
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
    have hs := Real.sqrt_le_sqrt (show ((p:ℝ)^2)^2 ≤ ((p:ℝ)^2-1)*((p:ℝ)^2+3) by
      nlinarith [sq_nonneg ((p:ℝ)-3)])
    rw [Real.sqrt_sq (sq_nonneg _)] at hs
    refine le_trans (b := (p:ℝ)^2 / (4 * Real.sqrt 6 * (p:ℝ)^3)) ?_
      (div_le_div_of_nonneg_right hs (by positivity))
    field_simp
    norm_num
  · rwa [div_div]

#print axioms odd_cyclic_threshold
#print axioms odd_cyclic_order
end
end MAIS.Decay
