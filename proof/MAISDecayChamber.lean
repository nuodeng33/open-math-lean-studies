module

public import MAISDecayCurve

@[expose] public section

/-! Differentiating smooth chamber extensions. A derivative recorded here
enters the Clarke hull only via approximation by actual strict chambers. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]

abbrev Gate (ι G : Type*) := ι → G → G → ℝ

def maskedLogit (m : Gate ι G) (x : Weights ι G) (a b c : G) :=
  ∑ i, m i a b * (x.1 i a + x.2.1 i b) * x.2.2 i c

def maskedEnergy (m : Gate ι G) (rate : ℝ) (x : Weights ι G) :=
  tableMean (fun a b => crossEntropy (maskedLogit m x a b) (a*b)) + rate * sizeSq x

def StrictMask (m : Gate ι G) (x : Weights ι G) : Prop :=
  ∀ i a b, (m i a b = 1 ∧ 0 < x.1 i a + x.2.1 i b) ∨
    (m i a b = 0 ∧ x.1 i a + x.2.1 i b < 0)

omit [Fintype ι] [Group G] [Fintype G] in
private theorem StrictMask.eventually {m : Gate ι G} {x : Weights ι G}
    [Finite ι] [Finite G] (h : StrictMask m x) : ∀ᶠ y in 𝓝 x, StrictMask m y := by
  unfold StrictMask
  refine eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  have hc : Continuous (fun y : Weights ι G => y.1 i a + y.2.1 i b) := by fun_prop
  rcases h i a b with ⟨he, hp⟩|⟨he,hn⟩
  · filter_upwards [(hc.continuousAt (x := x)).eventually (lt_mem_nhds hp)] with y hy
    exact Or.inl ⟨he,hy⟩
  · filter_upwards [(hc.continuousAt (x := x)).eventually (gt_mem_nhds hn)] with y hy
    exact Or.inr ⟨he,hy⟩

private theorem StrictMask.agree {m : Gate ι G} {x : Weights ι G}
    (h : StrictMask m x) (r : ℝ) : energy r x = maskedEnergy m r x := by
  have he : networkLogits x.1 x.2.1 x.2.2 = maskedLogit m x := by
    funext a b c
    unfold networkLogits maskedLogit
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h i a b with ⟨hm,hp⟩|⟨hm,hn⟩
    · rw [hm, max_eq_right hp.le, one_mul, mul_comm]
    · rw [hm, max_eq_left hn.le, zero_mul, zero_mul, mul_zero]
  unfold energy decayObjective networkCrossEntropy
  rw [he]
  rfl

theorem masked_smooth (m : Gate ι G) (r : ℝ) : ContDiff ℝ 1 (maskedEnergy m r) := by
  have hce (a b : G) : ContDiff ℝ 1 (fun x : Weights ι G =>
      crossEntropy (maskedLogit m x a b) (a*b)) := by
    unfold crossEntropy maskedLogit
    apply ContDiff.sub _ (by fun_prop)
    apply ContDiff.log (by fun_prop)
    exact fun _ => (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  unfold maskedEnergy tableMean
  exact ((ContDiff.sum fun a _ => ContDiff.sum fun b _ => hce a b).div_const _).add
    (contDiff_const.mul (by unfold sizeSq networkSqNorm parameterSqNorm sqNorm; fun_prop))

theorem masked_in_clarke (m : Gate ι G) (r : ℝ) (x : Weights ι G)
    (hx : x ∈ closure {y | StrictMask m y}) :
    fderiv ℝ (maskedEnergy m r) x ∈ clarkeHull (energy r) x := by
  let φ := fun y => (y, fderiv ℝ (maskedEnergy m r) y)
  have hc : Continuous φ := continuous_id.prodMk ((masked_smooth m r).continuous_fderiv one_ne_zero)
  have hp : MapsTo φ {y | StrictMask m y}
      {z : Weights ι G × (Weights ι G →L[ℝ] ℝ) | HasFDerivAt (energy r) z.2 z.1} := by
    intro y hy
    change StrictMask m y at hy
    exact (((masked_smooth m r).differentiable one_ne_zero y).hasFDerivAt).congr_of_eventuallyEq
      (hy.eventually.mono fun _ hz => hz.agree r)
  exact subset_closure (subset_convexHull ℝ _ (hp.closure hc hx))

def logitsDelta (m : Gate ι G) (x y : Weights ι G) (a b c : G) :=
  ∑ i, m i a b * ((y.1 i a + y.2.1 i b) * x.2.2 i c +
    (x.1 i a + x.2.1 i b) * y.2.2 i c)

def rowDelta (z d : G → ℝ) (ℓ : G) :=
  (∑ c, Real.exp (z c) * d c) / (∑ c, Real.exp (z c)) - d ℓ

omit [Group G] [Fintype G] in
private theorem logit_deriv (m : Gate ι G) (x y : Weights ι G) (a b c : G) :
    HasDerivAt (fun s : ℝ => maskedLogit m (x + s • y) a b c) (logitsDelta m x y a b c) 0 := by
  unfold maskedLogit logitsDelta
  apply HasDerivAt.fun_sum
  intro i _
  have line (u v : ℝ) : HasDerivAt (fun s => u + s*v) v 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const v).const_add u)
  have hd := ((((line (x.1 i a) (y.1 i a)).add (line (x.2.1 i b) (y.2.1 i b))).const_mul
    (m i a b)).mul (line (x.2.2 i c) (y.2.2 i c)))
  convert hd using 1
  simp only [Pi.add_apply, zero_mul, add_zero]
  ring

private theorem row_deriv (m : Gate ι G) (x y : Weights ι G) (a b : G) :
    HasDerivAt (fun s : ℝ => crossEntropy (maskedLogit m (x + s • y) a b) (a*b))
      (rowDelta (maskedLogit m x a b) (logitsDelta m x y a b) (a*b)) 0 := by
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => (logit_deriv m x y a b c).exp)
  have hz := (hh.log (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne').sub
    (logit_deriv m x y a b (a*b))
  unfold crossEntropy rowDelta
  convert hz using 1 <;> first | (funext t; rfl) | simp only [zero_smul, add_zero]

omit [Group G] in
private theorem quad_deriv (x y : Weights ι G) :
    HasDerivAt (fun s : ℝ => sizeSq (x + s • y)) (2 * parameterPair x y) 0 := by
  have hs (u v : G → ℝ) :
      HasDerivAt (fun s : ℝ => sqNorm (u + s • v)) (2 * ∑ a, u a * v a) 0 := by
    unfold sqNorm
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum
    intro a _
    have line : HasDerivAt (fun s : ℝ => u a + s*v a) (v a) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).mul_const (v a)).const_add (u a))
    convert line.pow 2 using 1
    simp [mul_assoc]
  unfold sizeSq networkSqNorm parameterSqNorm parameterPair
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  rw [mul_add, mul_add]
  exact ((hs (x.1 i) (y.1 i)).add (hs (x.2.1 i) (y.2.1 i))).add (hs (x.2.2 i) (y.2.2 i))

/-- The action on an arbitrary direction, in all widths. -/
theorem masked_deriv (m : Gate ι G) (rate : ℝ) (x y : Weights ι G) :
    fderiv ℝ (maskedEnergy m rate) x y =
      tableMean (fun a b => rowDelta (maskedLogit m x a b) (logitsDelta m x y a b) (a*b)) +
        2 * rate * parameterPair x y := by
  have hpath : HasDerivAt (fun s : ℝ => x + s • y) y 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const y).const_add x
  have d := ((masked_smooth m rate).differentiable one_ne_zero x).hasFDerivAt
  have dd := d.comp_hasDerivAt_of_eq 0 hpath (by simp)
  have hrows := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => row_deriv m x y a b))
  have hall := (hrows.div_const ((Fintype.card G : ℝ)^2)).add ((quad_deriv x y).const_mul rate)
  rw [show 2 * rate * parameterPair x y = rate * (2 * parameterPair x y) by ring]
  exact dd.unique hall

#print axioms masked_in_clarke
#print axioms masked_deriv
end
end MAIS.Decay
