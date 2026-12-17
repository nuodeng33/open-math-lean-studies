module

public import GroupDecayPalomarNumerals

public import MAISDecayObjective

@[expose] public section

/-! Equality in the universal decay bound.  All sums, parameters and the
threshold are the ones from the published group-decay reproduction package. -/
namespace MAIS.Decay
noncomputable section

private def gap (x y z : ℝ) : ℝ :=
  x^2 + y^2 + z^2 - (4 * Real.sqrt 2) * (z * max 0 (x+y)) +
    Real.sqrt 2 * (z * (2*x + |x|)) + Real.sqrt 2 * (z * (2*y + |y|))

/-- Pointwise rigidity, without invoking an equality case of Cauchy–Schwarz. -/
private theorem gap_spec (x y z : ℝ) :
    0 ≤ gap x y z ∧ (gap x y z = 0 →
      |x| = |y| ∧ z * |x| = Real.sqrt 2 * x * y) := by
  have rel : 2 * max 0 (x+y) = x+y+|x+y| := by
    rcases le_total 0 (x+y) with h|h
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · rw [max_eq_left h, abs_of_nonpos h]; ring
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have identity : gap x y z =
      (z - Real.sqrt 2 * (|x+y| - (|x|+|y|)/2))^2 +
      (|x|-|y|)^2 / 2 + 2 * |x+y| * (|x|+|y| - |x+y|) := by
    unfold gap
    rw [sub_sq, mul_pow, hs]
    linear_combination -2 * Real.sqrt 2 * z * rel - (sq_abs x) - (sq_abs y)
  rw [identity]
  have a := sq_nonneg (z - Real.sqrt 2 * (|x+y| - (|x|+|y|)/2))
  have b := sq_nonneg (|x|-|y|)
  have c := mul_nonneg (show 0 ≤ 2 * |x+y| by positivity) (sub_nonneg.mpr (abs_add_le x y))
  refine ⟨by linarith, fun eq => ?_⟩
  have ha : z = Real.sqrt 2 * (|x+y| - (|x|+|y|)/2) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hb : |x| = |y| := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  refine ⟨hb, ?_⟩
  rw [ha]
  rcases abs_eq_abs.mp hb with h|h
  · subst y
    rw [← two_mul, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linear_combination Real.sqrt 2 * (sq_abs x)
  · subst x
    rw [neg_add_cancel, abs_zero, abs_neg]
    linear_combination -Real.sqrt 2 * (sq_abs y)

variable {G : Type*} [Group G] [Fintype G]

private theorem sharp_iff_gap_zero (u v w : G → ℝ) :
    correlation u v w = universalBound G * parameterSqNorm u v w ↔
      (∑ a, ∑ b, gap (u a) (v b) (center w (a*b))) +
        (Fintype.card G : ℝ)^2 * (mean w)^2 = 0 := by
  have hg : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have ms : mean w * Fintype.card G = ∑ a, w a := div_mul_cancel₀ _ hg.ne'
  have cs : ∑ a, center w a = 0 := by
    simp only [center, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← ms]; ring
  have norm : sqNorm (center w) = sqNorm w - Fintype.card G * mean w ^ 2 := by
    simp only [sqNorm, center, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ms]
    ring
  have row (a : G) : (∑ b, center w (a*b) * (2*u a + |u a|)) = 0 := by
    rw [← Finset.sum_mul, show (∑ b, center w (a*b)) = 0 from
      (Equiv.sum_comp (Equiv.mulLeft a) (center w)).trans cs, zero_mul]
  have col : (∑ a, ∑ b, center w (a*b) * (2*v b + |v b|)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b _
    rw [← Finset.sum_mul, show (∑ a, center w (a*b)) = 0 from
      (Equiv.sum_comp (Equiv.mulRight b) (center w)).trans cs, zero_mul]
  have rowSq (a : G) : ∑ b, center w (a*b) ^ 2 = sqNorm (center w) :=
    Equiv.sum_comp (Equiv.mulLeft a) (fun b => (center w b)^2)
  have total : (∑ a, ∑ b, gap (u a) (v b) (center w (a*b))) +
      (Fintype.card G : ℝ)^2 * (mean w)^2 =
      (Fintype.card G : ℝ) * parameterSqNorm u v w -
      (4 * Real.sqrt 2) * (∑ a, ∑ b, center w (a*b) * max 0 (u a+v b)) := by
    simp only [gap, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, row, col, rowSq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [norm]
    unfold parameterSqNorm sqNorm
    ring
  rw [total, correlation, universalBound, one_div_mul_eq_div,
    div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro hn; apply mul_right_cancel₀ hg.ne'; linear_combination -hn
  · intro hn; linear_combination -(Fintype.card G : ℝ) * hn

private theorem sharp_pointwise {u v w : G → ℝ}
    (he : correlation u v w = universalBound G * parameterSqNorm u v w) :
    mean w = 0 ∧ ∀ a b, |u a| = |v b| ∧ w (a*b) * |u a| = Real.sqrt 2 * u a * v b := by
  have hg : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have total := (sharp_iff_gap_zero u v w).mp he
  have nonneg (a b : G) := (gap_spec (u a) (v b) (center w (a*b))).1
  have rows (a : G) := Finset.sum_nonneg (s := Finset.univ) (fun b _ => nonneg a b)
  obtain ⟨hgap, hm⟩ := (add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun a _ => rows a) (by positivity)).mp total
  have mw := sq_eq_zero_iff.mp ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero 2 hg.ne'))
  refine ⟨mw, fun a b => ?_⟩
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => rows i)).mp hgap a (Finset.mem_univ _)
  have point := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonneg a i)).mp hrow b (Finset.mem_univ _)
  simpa only [center, mw, sub_zero] using (gap_spec _ _ _).2 point

/-- Equation (2) in the paper; the sign character is not fixed in advance. -/
def SignNeuron (u v w : G → ℝ) : Prop :=
  letI : (2 : ℕ).AtLeastTwo := groupPalomarNat2
  ∃ (h ε η : ℝ) (χ : G → ℝ), 0 < h ∧ (ε = 1 ∨ ε = -1) ∧ (η = 1 ∨ η = -1) ∧
    (∀ a, χ a = 1 ∨ χ a = -1) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧ (∃ a, χ a = -1) ∧
    (∀ a, u a = h * ε * χ a) ∧ (∀ a, v a = h * η * χ a) ∧
    (∀ a, w a = Real.sqrt 2 * h * ε * η * χ a)

private theorem sign_ratio {x y : ℝ} (h : |x| = |y|) (hy : y ≠ 0) :
    x / y = 1 ∨ x / y = -1 := by
  rcases abs_eq_abs.mp h with rfl|h'
  · exact Or.inl (div_self hy)
  · right; rw [h', neg_div, div_self hy]

/-- Every attaining nonzero neuron is a signed, scaled character neuron. -/
theorem signNeuron_of_sharp {u v w : G → ℝ} (hp : 0 < parameterSqNorm u v w)
    (he : correlation u v w = universalBound G * parameterSqNorm u v w) :
    SignNeuron u v w := by
  obtain ⟨hm, pt⟩ := sharp_pointwise he
  let h := |u 1|
  have hu (a : G) : |u a| = h := (pt a 1).1.trans (pt 1 1).1.symm
  have hv (a : G) : |v a| = h := (pt 1 a).1.symm
  have hpos : 0 < h := by
    by_contra! hc
    have hz : h = 0 := le_antisymm hc (abs_nonneg _)
    have u0 (a : G) : u a = 0 := abs_eq_zero.mp ((hu a).trans hz)
    have v0 (a : G) : v a = 0 := abs_eq_zero.mp ((hv a).trans hz)
    have bad : 0 < correlation u v w := by
      rw [he, universalBound]
      have hg : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      positivity
    simp [correlation, u0, v0] at bad
  have u1 : u 1 ≠ 0 := abs_pos.mp hpos
  have v1 : v 1 ≠ 0 := abs_pos.mp ((hv 1).symm ▸ hpos : 0 < |v 1|)
  have s2 : Real.sqrt 2 ≠ 0 := by positivity
  have ww (a : G) : w a * h = Real.sqrt 2 * u a * v 1 := by
    simpa only [mul_one, hu] using (pt a 1).2
  have prod (a b : G) : u (a*b) * v 1 = u a * v b := by
    apply mul_left_cancel₀ s2
    rw [← mul_assoc, ← mul_assoc, ← ww, ← (pt a b).2, hu]
  have mixed (a : G) : u a * v 1 = u 1 * v a := by
    simpa only [one_mul] using prod 1 a
  let χ (a : G) := u a / u 1
  have sign (a : G) : χ a = 1 ∨ χ a = -1 := sign_ratio (hu a) u1
  have mul (a b : G) : χ (a*b) = χ a * χ b := by
    dsimp [χ]
    field_simp
    apply mul_right_cancel₀ v1
    linear_combination u 1 * prod a b - u a * mixed b
  have ws (a : G) : w a = Real.sqrt 2 * h * (u 1 / h) * (v 1 / h) * χ a := by
    dsimp [χ]
    field_simp
    linear_combination ww a
  have neg : ∃ a, χ a = -1 := by
    by_contra! hn
    have co (a : G) : χ a = 1 := (sign a).resolve_right (hn a)
    have const (a : G) : w a = w 1 := by rw [ws a, ws 1, co, co]
    have hg : (Fintype.card G : ℝ) ≠ 0 := by positivity
    have hmean : mean w = w 1 := by
      unfold mean
      rw [Finset.sum_congr (s₂ := Finset.univ) rfl (fun a _ => const a)]
      simp [hg]
    have w0 := hmean.symm.trans hm
    have bad := ww 1
    rw [w0, zero_mul] at bad
    exact (mul_ne_zero (mul_ne_zero s2 u1) v1) bad.symm
  refine ⟨h, u 1/h, v 1/h, χ, hpos,
    sign_ratio (by rw [abs_of_pos hpos]) hpos.ne',
    sign_ratio (by rw [abs_of_pos hpos, hv]) hpos.ne', sign, mul, neg, ?_, ?_, ws⟩
  · intro a; dsimp [χ]; field_simp
  · intro a; dsimp [χ]; field_simp
    first | exact (mixed a).symm | linear_combination -(mixed a)

omit [Fintype G] in
/-- Attainment of the sharp universal bound forces an index-two kernel. -/
theorem SignNeuron.index_two {u v w : G → ℝ} (s : SignNeuron u v w) :
    ∃ H : Subgroup G, H.index = 2 := by
  obtain ⟨_, _, _, χ, _, _, _, sign, mul, ⟨a, ha⟩, _⟩ := s
  have one : χ 1 = 1 := by
    have t := mul 1 a
    rw [one_mul, ha] at t
    linarith
  let H : Subgroup G := {
    carrier := {x | χ x = 1}
    one_mem' := one
    mul_mem' := by
      intro x y hx hy
      change χ x = 1 at hx
      change χ y = 1 at hy
      change χ (x*y) = 1
      rw [mul, hx, hy, mul_one]
    inv_mem' := by
      intro x hx
      change χ x = 1 at hx
      change χ x⁻¹ = 1
      simpa only [inv_mul_cancel, one, hx, mul_one] using (mul x⁻¹ x).symm }
  refine ⟨H, Subgroup.index_eq_two_iff.mpr ⟨a, fun b => ?_⟩⟩
  change Xor (χ (b*a) = 1) (χ b = 1)
  rw [xor_iff_iff_not, mul, ha]
  rcases sign b with h|h <;> norm_num [h]

/-- The converse missing from the release, paired with its existing forward theorem. -/
theorem decayThreshold_eq_universal_iff_index_two :
    decayThreshold G = universalBound G ↔ ∃ H : Subgroup G, H.index = 2 := by
  constructor
  · intro eq
    obtain ⟨u, v, w, hp, he⟩ := (decayThreshold_isGreatest (G := G)).1
    rw [eq] at he
    exact (signNeuron_of_sharp hp ((eq_div_iff hp.ne').mp he).symm).index_two
  · rintro ⟨H, hH⟩
    exact decayThreshold_eq_universal_of_index_two H hH

/-- The strict half of Proposition 3, in fact on every odd-order finite group. -/
theorem decayThreshold_lt_of_odd (h : Odd (Fintype.card G)) :
    decayThreshold G < universalBound G := by
  refine lt_of_le_of_ne decayThreshold_le_universal ?_
  intro he
  obtain ⟨H, hH⟩ := decayThreshold_eq_universal_iff_index_two.mp he
  obtain ⟨k, hk⟩ := h
  have hc := H.index_mul_card
  rw [hH, Nat.card_eq_fintype_card (α := G)] at hc
  omega


private theorem gap_sign {h s t : ℝ} (hp : 0 < h) (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) : gap (h*s) (h*t) (Real.sqrt 2 * h * s * t) = 0 := by
  have pos : 0 ≤ h+h := by linarith
  have neg : -h + -h ≤ 0 := by linarith
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    simp only [gap, mul_one, mul_neg_one, neg_neg, abs_neg, abs_of_pos hp, add_neg_cancel,
      neg_add_cancel, max_self, max_eq_right pos, max_eq_left neg] <;>
    ring_nf <;> norm_num [sq]

theorem SignNeuron.sharp {u v w : G → ℝ} (s : SignNeuron u v w) :
    correlation u v w = universalBound G * parameterSqNorm u v w := by
  obtain ⟨h, ε, η, χ, hp, se, sn, sign, mul, ⟨d, hd⟩, hu, hv, hw⟩ := s
  have cs : ∑ a, χ a = 0 := by
    have e : (∑ a, χ (d*a)) = ∑ a, χ a := Equiv.sum_comp (Equiv.mulLeft d) χ
    simp only [mul, hd, neg_one_mul, Finset.sum_neg_distrib] at e
    linarith
  have hm : mean w = 0 := by
    simp only [mean, hw, ← Finset.mul_sum, cs, mul_zero, zero_div]
  have ps (r : ℝ) (hr : r = 1 ∨ r = -1) (a : G) :
      r * χ a = 1 ∨ r * χ a = -1 := by
    rcases hr with rfl|rfl <;> rcases sign a with h'|h' <;> norm_num [h']
  apply (sharp_iff_gap_zero u v w).mpr
  rw [hm, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, add_zero]
  refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
  rw [center, hm, sub_zero, hw, hu, hv, mul]
  convert gap_sign hp (ps ε se a) (ps η sn b) using 2 <;> ring

/-- All finite widths: each component vanishes or is exactly of form (2).
The sign character is quantified separately for every nonzero component. -/
theorem network_sharp_iff {ι : Type*} [Fintype ι] (u v w : ι → G → ℝ) :
    networkCorrelation u v w = universalBound G * networkSqNorm u v w ↔
      ∀ i, (u i = 0 ∧ v i = 0 ∧ w i = 0) ∨ SignNeuron (u i) (v i) (w i) := by
  unfold networkCorrelation networkSqNorm
  rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  constructor
  · intro ht i
    have he := (Finset.sum_eq_zero_iff_of_nonpos
      (fun j _ => sub_nonpos.mpr (correlation_le_universal (u j) (v j) (w j)))).mp ht i
        (Finset.mem_univ _)
    by_cases hz : u i = 0 ∧ v i = 0 ∧ w i = 0
    · exact Or.inl hz
    right
    apply signNeuron_of_sharp _ (sub_eq_zero.mp he)
    have nz : (fun _ : Unit => u i) ≠ 0 ∨ (fun _ : Unit => v i) ≠ 0 ∨
        (fun _ : Unit => w i) ≠ 0 := by
      by_contra! h
      exact hz ⟨congrFun h.1 (), congrFun h.2.1 (), congrFun h.2.2 ()⟩
    simpa [networkSqNorm] using networkSqNorm_pos_of_weights_ne_zero _ _ _ nz
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    rcases h i with ⟨hu,hv,hw⟩|s
    · simp [hu, hv, hw, correlation, parameterSqNorm, sqNorm]
    · exact sub_eq_zero.mpr s.sharp



/-- The paper defines the quantity on a sphere, not as a ratio. This also
proves attainment for every positive finite width, not merely an upper bound. -/
theorem decayThreshold_network_sphere {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsGreatest {r : ℝ | ∃ u v w : ι → G → ℝ,
      networkSqNorm u v w = 1 ∧ r = networkCorrelation u v w} (decayThreshold G) := by
  constructor
  · obtain ⟨u, v, w, hp, he⟩ := (decayThreshold_isGreatest (G := G)).1
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨U, V, W, hc, hn⟩ := MAIS.Decay.embed_one_neuron i u v w
    rw [← hn] at hp
    rw [← hc, ← hn] at he
    let s := (Real.sqrt (networkSqNorm U V W))⁻¹
    have h := MAIS.Decay.normalized_weights U V W hp
    exact ⟨fun j a => s * U j a, fun j a => s * V j a, fun j a => s * W j a,
      h.1, he.trans h.2.symm⟩
  · rintro r ⟨u, v, w, hn, rfl⟩
    have h := (network_bound_iff (decayThreshold G)).2
      ((decayThreshold_le_iff_single_bound _).1 le_rfl) u v w
    rwa [hn, mul_one] at h

theorem decayThreshold_unit_sphere :
    IsGreatest {r : ℝ | ∃ u v w : G → ℝ,
      parameterSqNorm u v w = 1 ∧ r = correlation u v w} (decayThreshold G) := by
  have net := decayThreshold_network_sphere (ι := Unit) (G := G)
  constructor
  · obtain ⟨u, v, w, hn, he⟩ := net.1
    exact ⟨u (), v (), w (), by simpa [networkSqNorm, networkCorrelation] using And.intro hn he⟩
  · rintro r ⟨u, v, w, hn, he⟩
    exact net.2 ⟨fun _ => u, fun _ => v, fun _ => w,
      by simpa [networkSqNorm, networkCorrelation] using And.intro hn he⟩

open Filter Topology

/-- The origin is a *local* minimum exactly at and above the sharp threshold.
This supplies the subcritical local (not just global) assertion of Theorem 1. -/
theorem decayObjective_local_threshold {ι : Type*} [Fintype ι] [Nonempty ι] (rate : ℝ) :
    IsLocalMin (fun x : (ι → G → ℝ) × (ι → G → ℝ) × (ι → G → ℝ) =>
      decayObjective rate x.1 x.2.1 x.2.2) 0 ↔ decayThreshold G ≤ rate := by
  constructor
  · intro hl
    apply (decayThreshold_le_iff_single_bound rate).2
    apply (network_bound_iff (ι := ι) rate).1
    intro u v w
    by_contra! h
    let path := fun t : ℝ => ((fun i a => Real.sqrt t * u i a),
      (fun i a => Real.sqrt t * v i a), (fun i a => Real.sqrt t * w i a))
    have cont : Continuous path := by unfold path; fun_prop
    have h0 : path 0 = 0 := by ext <;> simp [path]
    have ht : Tendsto path (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [h0] using (cont.continuousWithinAt
        (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto
    obtain ⟨t, hlow, hhigh⟩ := ((ht.eventually hl).and
      (decayObjective_improves_at_small_scales u v w h)).exists
    exact (not_lt_of_ge hlow) hhigh
  · intro h
    exact Filter.Eventually.of_forall (fun x =>
      (decayObjective_exact_threshold (G := G) (ι := ι) rate).2 h x.1 x.2.1 x.2.2)

#print axioms signNeuron_of_sharp
#print axioms decayThreshold_eq_universal_iff_index_two
#print axioms decayThreshold_lt_of_odd
#print axioms SignNeuron.sharp
#print axioms network_sharp_iff
#print axioms decayThreshold_network_sphere
#print axioms decayThreshold_unit_sphere
#print axioms decayObjective_local_threshold
end
end MAIS.Decay

