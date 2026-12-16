import MAISDecayChamber
import MAISDecayRayClock

/-! Approximating both sign-ray gate patterns in the full parameter space,
including every inactive neuron, and evaluating their convex combination. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

structure IsSign (χ : G → ℝ) : Prop where
  sign : ∀ a, χ a = 1 ∨ χ a = -1
  mul : ∀ a b, χ (a*b) = χ a * χ b
  neg : ∃ a, χ a = -1

variable {χ : G → ℝ}

open private MAIS.Decay.sign_sum_zero from MAISDecay

theorem IsSign.sum_zero (s : IsSign χ) : ∑ a, χ a = 0 :=
  MAIS.Decay.sign_sum_zero χ s.mul s.neg

def signPoint (i : ι) (χ : G → ℝ) (h : ℝ) : Weights ι G :=
  (fun j a => if j = i then h * χ a else 0,
   fun j a => if j = i then h * χ a else 0,
   fun j a => if j = i then Real.sqrt 2 * h * χ a else 0)

def signGate (i : ι) (χ : G → ℝ) (q : ℝ) : Gate ι G :=
  fun j a b => if j = i then
    (if χ a = χ b then (if χ a = 1 then 1 else 0) else q) else 0

/-- q = 0 or 1 means that *all* tied gates switch together. The remaining
neurons are approached through strictly negative preactivations. -/
theorem IsSign.in_clarke (s : IsSign χ) (i : ι) {h q : ℝ} (hp : 0 < h)
    (hq : q = 0 ∨ q = 1) (r : ℝ) :
    fderiv ℝ (maskedEnergy (signGate i χ q) r) (signPoint i χ h) ∈
      clarkeHull (energy r) (signPoint i χ h) := by
  let X := fun t : ℝ => (fun (j : ι) a =>
    if j = i then h*χ a + (2*q-1)*t else -t)
  let Y := fun t => (X t, X t, (signPoint i χ h).2.2)
  have h0 : Y 0 = signPoint i χ h := by ext <;> simp [Y,X,signPoint]
  have hX : Continuous X := by
    refine continuous_pi fun j => continuous_pi fun a => ?_
    by_cases he : j=i <;> simp only [X, he, if_true, if_false] <;> fun_prop
  have hc : Continuous Y := hX.prodMk (hX.prodMk continuous_const)
  have ht : Tendsto Y (𝓝[>] 0) (𝓝 (signPoint i χ h)) := by
    rw [← h0]
    exact hc.continuousWithinAt.tendsto
  apply masked_in_clarke
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with t ht1 ht2
  change 0 < t at ht1
  change t < h at ht2
  intro j a b
  by_cases he : j=i
  · subst j
    rcases s.sign a with ha|ha <;> rcases s.sign b with hb|hb <;>
      rcases hq with rfl|rfl <;> norm_num [Y, X, signGate, ha, hb] <;> linarith
  · simp [Y, X, signGate, he]
    linarith

omit [Group G] [Fintype G] in
private theorem ray_logits (i : ι) (χ : G → ℝ) (q h : ℝ) (a b c : G) :
    maskedLogit (signGate i χ q) (signPoint i χ h) a b c =
      (if χ a = χ b then (if χ a = 1 then 1 else 0) else q) *
        (h * χ a + h * χ b) * (Real.sqrt 2 * h * χ c) := by
  unfold maskedLogit
  rw [Finset.sum_eq_single i]
  · simp [signGate,signPoint]
  · intro j _ hj; simp [signGate,hj]
  · simp

omit [Group G] [Fintype G] in
private theorem ray_delta (i : ι) (χ : G → ℝ) (q h : ℝ) (y : Weights ι G) (a b c : G) :
    logitsDelta (signGate i χ q) (signPoint i χ h) y a b c =
      (if χ a = χ b then (if χ a = 1 then 1 else 0) else q) *
        ((y.1 i a + y.2.1 i b) * (Real.sqrt 2 * h * χ c)
           + (h * χ a + h * χ b) * y.2.2 i c) := by
  unfold logitsDelta
  rw [Finset.sum_eq_single i]
  · simp [signGate,signPoint]
  · intro j _ hj; simp [signGate,hj]
  · simp

def avgTilt (χ : G → ℝ) (T : ℝ) (f : G → ℝ) :=
  (∑ c, (1 + T * χ c) * f c) / (Fintype.card G : ℝ)

private theorem IsSign.tilt (s : IsSign χ) (B : ℝ) (f : G → ℝ) (ℓ : G) :
    rowDelta (fun c => B * χ c) f ℓ = avgTilt χ (bias B) f - f ℓ := by
  let A := (Real.exp B + Real.exp (-B)) / 2
  have hp : 0 < A := by unfold A; positivity
  have e (c : G) : Real.exp (B*χ c) = A * (1 + bias B * χ c) := by
    rcases s.sign c with hc|hc <;> rw [hc] <;> simp only [mul_one, mul_neg_one] <;>
      unfold A bias <;> field_simp <;> ring
  have d : (∑ c, Real.exp (B * χ c)) = A * (Fintype.card G:ℝ) := by
    simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, s.sum_zero]
    simp
  unfold rowDelta avgTilt
  rw [d]
  simp only [e, mul_assoc, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hp.ne']

private theorem IsSign.tilt_split (s : IsSign χ) (T A H : ℝ) (f : G → ℝ) :
    avgTilt χ T (fun c => A * χ c + H * f c) = A*T + H * avgTilt χ T f := by
  have e (c : G) : (1 + T*χ c) * (A * χ c + H * f c) =
      A*χ c + A*T + H*((1+T*χ c)*f c) := by
    rcases s.sign c with hc|hc <;> rw [hc] <;> ring
  have hg : 0 < (Fintype.card G:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold avgTilt
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, s.sum_zero]
  field_simp
  ring

def rayRow (i : ι) (χ : G → ℝ) (h : ℝ) (y : Weights ι G) (q : ℝ) (a b : G) :=
  rowDelta (maskedLogit (signGate i χ q) (signPoint i χ h) a b)
    (logitsDelta (signGate i χ q) (signPoint i χ h) y a b) (a*b)

def rayBias (h : ℝ) := bias (2 * Real.sqrt 2 * h^2)

theorem IsSign.row_formula (s : IsSign χ) (i : ι) (h : ℝ)
    (y : Weights ι G) (q : ℝ) (a b : G) :
    rayRow i χ h y q a b =
      ((rayBias h - 1)/4 * ((1+χ a)*(1+χ b)) + q/2 * (1-χ a*χ b)) *
        (Real.sqrt 2*h) * (y.1 i a + y.2.1 i b) +
      h/2 * ((1+χ a)*(1+χ b)) * (avgTilt χ (rayBias h) (y.2.2 i) - y.2.2 i (a*b)) := by
  let D := Real.sqrt 2*h * (y.1 i a + y.2.1 i b)
  let M := signGate i χ q i a b
  let B := M * (h*χ a + h*χ b) * (Real.sqrt 2*h)
  let H := M * (h*χ a + h*χ b)
  have hz : maskedLogit (signGate i χ q) (signPoint i χ h) a b =
      (fun c => B * χ c) := by
    funext c
    rw [ray_logits]
    simp only [B, M, signGate, ↓reduceIte]
    ring
  have hd : logitsDelta (signGate i χ q) (signPoint i χ h) y a b =
      (fun c => (M*D) * χ c + H * y.2.2 i c) := by
    funext c
    rw [ray_delta]
    simp only [H, D, M, signGate, ↓reduceIte]
    ring
  unfold rayRow
  rw [hz, hd, s.tilt, s.tilt_split, s.mul]
  have h0 : bias 0 = 0 := by simp [bias]
  have hr : (h+h) * (Real.sqrt 2 * h) = 2 * Real.sqrt 2 * h^2 := by ring
  unfold B H M D rayBias
  rcases s.sign a with ha|ha <;> rcases s.sign b with hb|hb <;>
    norm_num [signGate, ha, hb, hr, h0] <;> ring

#print axioms IsSign.in_clarke
#print axioms IsSign.row_formula
end
end MAIS.Decay
