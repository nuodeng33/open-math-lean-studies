module

public import MAISDecayRayGate

@[expose] public section

/-! The sign-ray convex combination is evaluated against an arbitrary
direction. The group need not be abelian; left and right translations are
used separately. -/
namespace MAIS.Decay
noncomputable section
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
variable {χ : G → ℝ}

private theorem IsSign.input_sum (s : IsSign χ) (u v : G → ℝ) :
    (∑ a, ∑ b, (χ a+χ b+2*χ a*χ b)*(u a+v b)) =
      (Fintype.card G:ℝ) * ((∑ a, χ a*u a) + ∑ a, χ a*v a) := by
  have one (f : G → ℝ) : (∑ a, ∑ b, (χ a+χ b+2*χ a*χ b)*f a) =
      (Fintype.card G:ℝ) * ∑ a, χ a*f a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, s.sum_zero]
    ring
  have two : (∑ a, ∑ b, (χ a+χ b+2*χ a*χ b)*v b) = (Fintype.card G:ℝ) * ∑ a, χ a*v a := by
    rw [Finset.sum_comm, ← one]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [mul_add (χ _ + χ _ + _), Finset.sum_add_distrib]
  rw [one, two, mul_add]

private theorem IsSign.product_sum (s : IsSign χ) (f : G → ℝ) :
    (∑ a, ∑ b, ((1+χ a)*(1+χ b))*f (a*b)) =
      (Fintype.card G:ℝ) * ∑ c, (1 + χ c) * f c := by
  have e (a b : G) : ((1+χ a)*(1+χ b))*f (a*b) =
      (1+χ (a*b))*f (a*b) + χ a * f (a*b) + χ b * f (a*b) := by
    rw [s.mul]; ring
  have left (g : G → ℝ) (a : G) : ∑ b, g (a*b) = ∑ b, g b :=
    Equiv.sum_comp (Equiv.mulLeft a) g
  have right (b : G) : ∑ a, f (a*b) = ∑ a, f a :=
    Equiv.sum_comp (Equiv.mulRight b) f
  have h1 (a : G) : (∑ b, (1 + χ (a*b))*f (a*b)) = ∑ c, (1 + χ c)*f c :=
    left (fun c => (1+χ c)*f c) a
  have h2 : (∑ a, ∑ b, χ b * f (a*b)) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, right, ← Finset.sum_mul, s.sum_zero, zero_mul]
  simp only [e, Finset.sum_add_distrib, h2, h1, ← Finset.mul_sum, left f, ← Finset.sum_mul,
    s.sum_zero, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  ring

private theorem IsSign.output_sum (s : IsSign χ) (T : ℝ) (w : G → ℝ) :
    (∑ a, ∑ b, ((1+χ a)*(1+χ b))*(avgTilt χ T w - w (a*b))) =
      (Fintype.card G:ℝ) * (T-1) * ∑ c, χ c*w c := by
  have ha := s.product_sum (fun c => avgTilt χ T w - w c)
  refine ha.trans ?_
  have hg : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  simp only [mul_sub, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    one_mul, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, s.sum_zero]
  unfold avgTilt
  simp only [add_mul, one_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp
  ring

omit [Group G] in
theorem signPoint_pair (i : ι) (χ : G → ℝ) (h : ℝ) (y : Weights ι G) :
    parameterPair (signPoint i χ h) y =
      h * ((∑ a, χ a*y.1 i a) + ∑ a, χ a*y.2.1 i a) +
      (Real.sqrt 2 * h) * ∑ c, χ c*y.2.2 i c := by
  unfold parameterPair
  rw [Finset.sum_eq_single i]
  · simp only [signPoint, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    ring
  · intro j _ hj; simp [signPoint,hj]
  · simp

private theorem IsSign.blend (s : IsSign χ) (i : ι) (h : ℝ) (y : Weights ι G) :
    let ρ := (1-rayBias h)/2
    (1-ρ) * tableMean (rayRow i χ h y 0) + ρ * tableMean (rayRow i χ h y 1) =
      2 * universalBound G * (rayBias h-1) * parameterPair (signPoint i χ h) y := by
  let ρ := (1-rayBias h)/2
  let W := (rayBias h - 1)/4 * (Real.sqrt 2*h)
  have e (a b : G) : (1-ρ) * rayRow i χ h y 0 a b + ρ * rayRow i χ h y 1 a b =
      W * ((χ a + χ b + 2*χ a*χ b)*(y.1 i a + y.2.1 i b)) +
        h/2 * (((1+χ a)*(1+χ b))*(avgTilt χ (rayBias h) (y.2.2 i) - y.2.2 i (a*b))) := by
    rw [s.row_formula, s.row_formula]
    unfold W ρ
    ring
  have ex : (1-ρ) * tableMean (rayRow i χ h y 0) + ρ * tableMean (rayRow i χ h y 1) =
      tableMean (fun a b => (1-ρ)*rayRow i χ h y 0 a b + ρ*rayRow i χ h y 1 a b) := by
    simp only [tableMean, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  have hg : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 2 * universalBound G = Real.sqrt 2 / (4 * Fintype.card G) := by
    unfold universalBound
    field_simp
    norm_num [Real.sq_sqrt]
  dsimp only
  rw [ex, hr, signPoint_pair]
  simp only [tableMean, e, Finset.sum_add_distrib, ← Finset.mul_sum, s.input_sum, s.output_sum]
  unfold W
  field_simp
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

/-- At each positive amplitude the exact radial velocity is represented by
an actual Clarke differential in the full space, not just on a constrained
one-neuron submanifold. -/
theorem IsSign.ray_inclusion (s : IsSign χ) (i : ι) {h : ℝ} (hp : 0 < h) :
    ∃ p ∈ clarkeHull (energy (universalBound G)) (signPoint i χ h),
      ∀ y, p y = -parameterPair (signPoint i χ (rayVelocity (Fintype.card G) h)) y := by
  let ρ := (1-rayBias h)/2
  let D := fun q => fderiv ℝ (maskedEnergy (signGate i χ q) (universalBound G))
    (signPoint i χ h)
  have hcc : Convex ℝ (clarkeHull (energy (universalBound G)) (signPoint i χ h)) :=
    (convex_convexHull ℝ _).closure
  have hr : 0 < ρ := half_pos (sub_pos.mpr (bias_lt_one _))
  have hr' : 0 ≤ 1-ρ := by
    have ht : 0 < rayBias h := bias_pos (by positivity)
    unfold ρ; linarith
  have hd (q : ℝ) (hq : q=0 ∨ q=1) :
      D q ∈ clarkeHull (energy (universalBound G)) (signPoint i χ h) :=
    s.in_clarke i hp hq _
  refine ⟨(1-ρ) • D 0 + ρ • D 1,
    hcc (hd 0 (Or.inl rfl)) (hd 1 (Or.inr rfl)) hr' hr.le (by ring), ?_⟩
  intro y
  have hb : (1-ρ)*tableMean (rayRow i χ h y 0) + ρ*tableMean (rayRow i χ h y 1) =
      2 * universalBound G * (rayBias h-1) * parameterPair (signPoint i χ h) y :=
    s.blend i h y
  have he (q : ℝ) : D q y = tableMean (rayRow i χ h y q) +
      2 * universalBound G * parameterPair (signPoint i χ h) y := masked_deriv _ _ _ _
  have hv : parameterPair (signPoint i χ (rayVelocity (Fintype.card G) h)) y =
      -2 * universalBound G * rayBias h * parameterPair (signPoint i χ h) y := by
    rw [signPoint_pair, signPoint_pair]
    unfold rayVelocity universalBound rayBias
    ring
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, he, hv]
  linarith only [hb]

#print axioms IsSign.ray_inclusion
end
end MAIS.Decay
