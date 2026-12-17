module

public import MAISO2Bridge

@[expose] public section

/-! The output mean is an existing risk coordinate (target θ=0), so
no additional assumption on strategy measurability is required. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}

variable {ζ : ℝ} {n : ℕ} {g : Payoff Trials ScalarRows}

def nullCoord := θ (-1) (by norm_num)

theorem mean_average {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (u v : Ω → ℝ) (hu : Integrable u μ) (hv : Integrable v μ)
    (h : ∀ i, |u i-x| ≤ v i) : |(∫ i, u i ∂μ)-x| ≤ ∫ i, v i ∂μ := by
  have hh := (norm_integral_le_integral_norm (μ:=μ) (fun i => u i-x)).trans
    (integral_mono (hu.sub (integrable_const x)).norm hv
      (fun i => by rw [Real.norm_eq_abs]; exact h i))
  rw [integral_sub hu (integrable_const x),Real.norm_eq_abs] at hh
  simpa using hh

theorem mean_bound (hg : Plan Trials ScalarRows ζ n g)
    (hz : ζ ∈ Ico (0:ℝ) (1/2)) (π : Policy Trials) (u : Theta) :
    |g π () nullCoord-u.val ()| ≤ g π () u := by
  induction hg with
  | stop _ μ =>
    letI := μ.property
    apply mean_average μ.val _ _ (cost_int μ () nullCoord) (cost_int μ () u)
    intro a
    simp only [cost,Subsingleton.elim a.1 (),if_true,dist_coord,nullCoord,coord_θ]
    have hn : -1-coord (a.2 ()) ≤ 0 := by
      unfold coord
      linarith [show 0 ≤ (a.2 ()).val () from (a.2 ()).property.1 ()]
    rw [abs_of_nonpos hn,show -(-1-coord (a.2 ()))/2-u.val () =
      -((coord u-coord (a.2 ()))/2) by unfold coord;ring,
      abs_neg,abs_div,abs_of_pos (show (0:ℝ)<2 from zero_lt_two)]
  | ask q _ _ ihl ihr =>
    obtain ⟨hl,hu⟩ := freq_unit hz π q
    rw [abs_le] at ihl ihr ⊢
    constructor <;> linarith only [
      mul_le_mul_of_nonneg_left ihl.1 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left ihl.2 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left ihr.1 hl,mul_le_mul_of_nonneg_left ihr.2 hl]
  | tape μ f _ hi ih =>
    exact mean_average μ _ _ (hi π () nullCoord) (hi π () u) ih

theorem pair_mean (hg : Plan Trials ScalarRows ζ n g)
    (hz : ζ ∈ Ico (0:ℝ) (1/2)) {π : Policy Trials} (hp : pairLegal π x y δ)
    (hx : x ∈ Icc (-B) B) (hy : y ∈ Icc (-B) B) (hu : B ≤ 1)
    (ht : ∀ π i u, (π,u) ∈ experiment (interval B) guess δ i → g π i u ≤ t) :
    |g π () nullCoord-((x+y)/4+1/2)| ≤ t-(y-x)/4 := by
  have hh (z : ℝ) (hz' : z ∈ Icc (-B) B)
      (h : ∀ q : tasks (Fin 4), scalarRegret (slope q.val*z+shift q.val) (π ⟨(),q,()⟩) ≤ δ) :
      |g π () nullCoord - (z+1)/2| ≤ t := by
    let u := θ z ⟨by linarith [hz'.1],by linarith [hz'.2]⟩
    have he : coord u = z := coord_θ _
    apply (mean_bound hg hz π u).trans
    refine ht π () u ⟨?_,?_⟩
    · change coord u ∈ Icc _ _
      rwa [he]
    · rintro ⟨⟩ q
      rw [one_regret,he]
      exact h q
  have hl := abs_le.mp (hh x hx (fun q => (hp q).1))
  have hr := abs_le.mp (hh y hy (fun q => (hp q).2))
  rw [abs_le]
  constructor <;> linarith [hl.2,hr.1]

#print axioms pair_mean

end
end MAIS.O2.Scalar
